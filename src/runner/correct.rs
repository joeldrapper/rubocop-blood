//! Autocorrection support for the runner: which cops correct
//! (`AutocorrectLogic`), collating the cops' correctors into the file's
//! (`Team#collate_corrections`), writing the corrected source the way
//! upstream does, and the infinite-loop message.

use super::selection::AutocorrectMode;
use crate::config::{CopConfig, Value};
use crate::corrector::Corrector;
use crate::source::SourceFile;
use std::collections::{HashMap, HashSet};
use std::path::Path;
use std::sync::OnceLock;

/// `Runner::MAX_ITERATIONS`.
pub const MAX_ITERATIONS: usize = 200;

/// What the corrector needs to know about core cop classes
/// (`vendor/rubocop/autocorrect.json`, from `ruby/gen_autocorrect_meta.rb`).
struct Meta {
    supported: HashSet<String>,
    incompatible: HashMap<String, Vec<String>>,
}

fn meta() -> &'static Meta {
    static META: OnceLock<Meta> = OnceLock::new();
    META.get_or_init(|| {
        let v: serde_json::Value =
            serde_json::from_str(include_str!("../../vendor/rubocop/autocorrect.json"))
                .expect("vendored autocorrect metadata is valid");
        let strings = |v: &serde_json::Value| -> Vec<String> {
            v.as_array()
                .map(|l| {
                    l.iter()
                        .filter_map(|s| s.as_str().map(String::from))
                        .collect()
                })
                .unwrap_or_default()
        };
        Meta {
            supported: strings(&v["supported"]).into_iter().collect(),
            incompatible: v["incompatible"]
                .as_object()
                .map(|m| m.iter().map(|(k, l)| (k.clone(), strings(l))).collect())
                .unwrap_or_default(),
        }
    })
}

/// `Cop::Base.support_autocorrect?` of a core cop.
pub fn supports_autocorrect(cop: &str) -> bool {
    meta().supported.contains(cop)
}

/// `autocorrect_incompatible_with` of a core cop.
pub fn incompatible_with(cop: &str) -> Vec<String> {
    meta().incompatible.get(cop).cloned().unwrap_or_default()
}

/// `AutocorrectLogic#autocorrect?` for a cop that supports autocorrect,
/// in an autocorrecting run.
pub fn autocorrect_enabled(
    cop_config: &CopConfig,
    mode: AutocorrectMode,
    editor_mode: bool,
) -> bool {
    let v = cop_config.get("AutoCorrect");
    if matches!(v, Some(Value::Bool(false))) || v == Some(&Value::str("disabled")) {
        return false;
    }
    // `contextual_autocorrect_held_back?`: `--editor-mode` enables LSP mode.
    if editor_mode && v == Some(&Value::str("contextual")) {
        return false;
    }
    if mode.safe {
        return safe_autocorrect(cop_config);
    }
    true
}

/// `AutocorrectLogic#safe_autocorrect?`
pub fn safe_autocorrect(cop_config: &CopConfig) -> bool {
    let t = |k: &str| cop_config.get(k).is_none_or(Value::truthy);
    t("Safe") && t("SafeAutoCorrect")
}

/// One cop's corrector, for collation.
pub struct CopCorrection {
    /// The cop's position in the team (`Team#cops` order).
    pub order: usize,
    pub cop: String,
    pub corrector: Corrector,
    pub incompatible: Vec<String>,
}

/// `Team#collate_corrections`: merges the cops' correctors in team order.
/// A cop incompatible with one already applied is skipped
/// (`autocorrect_incompatible?`, either direction); a corrector that
/// clobbers the merged one is dropped (`suppress_clobbering`), and still
/// counts as applied. `None` when nothing is left to correct.
pub fn collate(len: usize, mut cops: Vec<CopCorrection>) -> Option<Corrector> {
    cops.sort_by_key(|c| c.order);
    let mut team = Corrector::new(len);
    let mut applied: Vec<&CopCorrection> = vec![];
    for c in &cops {
        if c.corrector.is_empty() {
            continue;
        }
        if applied
            .iter()
            .any(|a| c.incompatible.contains(&a.cop) || a.incompatible.contains(&c.cop))
        {
            continue;
        }
        let _ = team.merge(&c.corrector);
        applied.push(c);
    }
    (!team.is_empty()).then_some(team)
}

/// `Corrector#rewrite` as upstream writes it: the corrector rewrites
/// Parser's buffer source, so the unchanged parts of the file come out
/// re-encoded to UTF-8 and with LF line endings (`SourceFile::buffer_bytes`).
pub fn corrected_source(src: &SourceFile, corrector: &Corrector) -> Vec<u8> {
    corrector.rewrite_with(src.raw.len(), |b, e, out| src.buffer_bytes(b, e, out))
}

/// The message of the `Encoding::CompatibilityError` upstream's
/// `Corrector#rewrite` raises on `corrector` (see
/// [`crate::corrector::RubyEncoding`]): `Buffer#source` is ASCII-8BIT for a
/// binary file and UTF-8 otherwise, and its runs keep their ASCII-ness
/// (transcoding an ASCII-compatible encoding to UTF-8 maps non-ASCII bytes
/// to non-ASCII ones, CRLF to LF). `None` unless a cop tagged a replacement.
pub fn rewrite_encoding_error(src: &SourceFile, corrector: &Corrector) -> Option<String> {
    use crate::corrector::RubyEncoding;
    let enc = if src.encoding().is_binary() {
        RubyEncoding::Binary
    } else {
        RubyEncoding::Utf8
    };
    corrector.incompatible_encodings(src.raw.len(), enc, |b, e| src.raw[b..e].is_ascii())
}

/// `Util.replace_file_contents`: through symlinks, via a temporary file
/// renamed over the original (keeping its permissions), or a direct write
/// where that is not possible.
pub fn replace_file_contents(path: &Path, contents: &[u8]) -> std::io::Result<()> {
    let real = std::fs::canonicalize(path).unwrap_or_else(|_| path.to_path_buf());
    let meta = std::fs::metadata(&real);
    let writable = meta.as_ref().is_ok_and(|m| !m.permissions().readonly());
    if !writable {
        return std::fs::write(&real, contents);
    }
    let mut name = real
        .file_name()
        .map(|n| n.to_os_string())
        .unwrap_or_default();
    name.push(format!(
        ".{}.{}.rubocop.tmp",
        std::process::id(),
        std::time::SystemTime::now()
            .duration_since(std::time::UNIX_EPOCH)
            .map_or(0, |d| d.subsec_nanos())
    ));
    let tmp = real.with_file_name(name);
    let via_tmp = (|| {
        std::fs::write(&tmp, contents)?;
        if let Ok(m) = &meta {
            std::fs::set_permissions(&tmp, m.permissions())?;
        }
        std::fs::rename(&tmp, &real)
    })();
    if via_tmp.is_err() {
        let _ = std::fs::remove_file(&tmp);
        return std::fs::write(&real, contents);
    }
    Ok(())
}

/// `Runner::InfiniteCorrectionLoop#message`: the cops of each iteration
/// from `start` on (`offenses_by_iteration[loop_start..]`).
pub fn infinite_loop_message(path: &str, by_iteration: &[Vec<String>], start: usize) -> String {
    let cause: Vec<String> = by_iteration[start.min(by_iteration.len())..]
        .iter()
        .map(|cops| {
            let mut seen = HashSet::new();
            cops.iter()
                .filter(|c| seen.insert(c.as_str()))
                .cloned()
                .collect::<Vec<_>>()
                .join(", ")
        })
        .collect();
    format!(
        "Infinite loop detected in {path} and caused by {}",
        cause.join(" -> ")
    )
}

#[cfg(test)]
mod tests {
    use super::*;

    fn cc(n: &str, order: usize, b: usize, text: &str, incompatible: &[&str]) -> CopCorrection {
        let mut c = Corrector::new(10);
        c.replace(b, b + 1, text).unwrap();
        CopCorrection {
            order,
            cop: n.into(),
            corrector: c,
            incompatible: incompatible.iter().map(|s| s.to_string()).collect(),
        }
    }

    #[test]
    fn collates_in_team_order_skipping_incompatible_and_clobbering() {
        let src = b"0123456789";
        let team = collate(
            10,
            vec![
                cc("B/Second", 2, 0, "y", &[]),
                cc("A/First", 1, 0, "x", &[]),
                cc("C/Third", 3, 5, "z", &["A/First"]),
                cc("D/Fourth", 4, 7, "w", &[]),
            ],
        )
        .unwrap();
        // B clobbers A's replacement (dropped); C is incompatible with A.
        assert_eq!(team.rewrite(src), b"x123456w89");
        assert!(collate(10, vec![]).is_none());
    }

    #[test]
    fn rewrites_crlf_and_encodings_as_upstream_writes_them() {
        let src = SourceFile::from_bytes("t.rb".into(), b"a = 1\r\nb = 2\r\n".to_vec());
        let mut c = Corrector::new(src.raw.len());
        c.replace(0, 1, "x").unwrap();
        assert_eq!(corrected_source(&src, &c), b"x = 1\nb = 2\n");
        let raw = b"# encoding: iso-8859-1\nx = '\xe9'\n".to_vec();
        let src = SourceFile::from_bytes("t.rb".into(), raw);
        let mut c = Corrector::new(src.raw.len());
        c.replace(23, 24, "y").unwrap();
        assert_eq!(
            corrected_source(&src, &c),
            "# encoding: iso-8859-1\ny = 'é'\n".as_bytes()
        );
    }

    #[test]
    fn infinite_loop_message_names_each_iteration() {
        let it = vec![
            vec!["A/B".to_string(), "A/B".to_string(), "C/D".to_string()],
            vec!["E/F".to_string()],
        ];
        assert_eq!(
            infinite_loop_message("/x.rb", &it, 0),
            "Infinite loop detected in /x.rb and caused by A/B, C/D -> E/F"
        );
    }
}
