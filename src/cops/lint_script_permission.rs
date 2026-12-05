//! `Lint/ScriptPermission`, native.
//!
//! Upstream (rubocop 1.92.3) works in `on_new_investigation`, not on the
//! AST: unless the run reads `--stdin` or the platform is Windows, a file
//! whose first line (`processed_source.lines[0]`) starts with `#!` and
//! that exists on disk but is not `File::Stat#executable?` gets an offense
//! on `processed_source.comments[0]`, with the file's basename in the
//! message. Parser-vs-Prism mapping:
//!
//! * No node is involved. `lines[0].start_with?('#!')` is the raw source
//!   starting with `#!` (Parser keeps a UTF-8 BOM in `lines[0]`, so a file
//!   with one never offends).
//! * `comments[0]` is then the shebang comment: from byte 0 to the end of
//!   the first line. Parser's buffer turns `\r\n` into `\n`, so a `\r`
//!   right before the newline is not part of it; a lone `\r` is.
//! * `File.exist?`/`File.stat` follow symlinks (`std::fs::metadata`).
//!   `executable?` is Ruby's `rb_stat_x`: for euid 0 any execute bit;
//!   otherwise the owner bit when the euid owns the file, else the group
//!   bit when the file's group is the real or effective gid or a
//!   supplementary group, else the other bit.
//!
//! Autocorrect: upstream's corrector block calls `FileUtils.chmod('+x')`
//! and leaves the corrector empty, so the offense's status is
//! `:unsupported` (never correctable). The offense carries that side
//! effect ([`Effect::ChmodPlusX`]); the runner performs it when the cop
//! corrects and no directive disables the offense.
//!
//! `--stdin`: upstream skips the cop ([`super::FileContext::stdin`]).

use super::util::offense;
use crate::config::{Config, CopConfig};
use crate::offense::{Effect, Offense, Severity};

pub const COP_NAME: &str = "Lint/ScriptPermission";

pub const COP: super::Cop = super::Cop {
    status: super::Status::Verified,
    native: Some(&ScriptPermission),
    notes: "Verified: spec corpus, 5 real repos (own and default config), \
            CRLF/BOM/lone-CR shebangs, symlinks, owner/group/other bits as root and non-root. \
            No options. Autocorrect (chmod +x) is native.",
};

pub struct ScriptPermission;

pub struct Cfg;

impl super::NativeCop for ScriptPermission {
    fn name(&self) -> &'static str {
        COP_NAME
    }

    fn configure(
        &self,
        _cop_config: &CopConfig,
        _config: &Config,
    ) -> Result<Box<dyn super::ConfiguredCop>, String> {
        Ok(Box::new(Cfg))
    }

    fn native_autocorrect(&self) -> bool {
        true
    }
}

impl super::ConfiguredCop for Cfg {
    fn investigate(&self, file: &super::FileContext<'_>) -> Vec<Offense> {
        // Upstream: `return if @options.key?(:stdin)`.
        if cfg!(windows) || file.stdin {
            return vec![];
        }
        let raw = &file.source.raw;
        if !raw.starts_with(b"#!") || executable(file.path) {
            return vec![];
        }
        let mut end = raw.iter().position(|&b| b == b'\n').unwrap_or(raw.len());
        if raw[..end].ends_with(b"\r") && end < raw.len() {
            end -= 1;
        }
        let basename = file
            .path
            .file_name()
            .map(|n| n.to_string_lossy().into_owned())
            .unwrap_or_default();
        let message = format!("Script file {basename} doesn't have execute permission.");
        let mut o = offense(COP_NAME, Severity::Warning, message, 0, end, None);
        o.effect = Some(Effect::ChmodPlusX);
        vec![o]
    }
}

/// Upstream's `executable?`: true for a path that doesn't exist.
#[cfg(unix)]
fn executable(path: &std::path::Path) -> bool {
    use std::os::unix::fs::MetadataExt;
    let Ok(meta) = std::fs::metadata(path) else {
        return true;
    };
    let mode = meta.mode();
    let euid = ids::euid();
    if euid == 0 {
        return mode & 0o111 != 0;
    }
    if meta.uid() == euid {
        return mode & 0o100 != 0;
    }
    if ids::group_member(meta.gid()) {
        return mode & 0o010 != 0;
    }
    mode & 0o001 != 0
}

#[cfg(not(unix))]
fn executable(_path: &std::path::Path) -> bool {
    true
}

/// The process's ids, as Ruby's `rb_stat_x` asks for them.
#[cfg(unix)]
mod ids {
    unsafe extern "C" {
        fn geteuid() -> u32;
        fn getgid() -> u32;
        fn getegid() -> u32;
        fn getgroups(size: i32, list: *mut u32) -> i32;
    }

    pub fn euid() -> u32 {
        // SAFETY: `geteuid` takes no arguments and cannot fail.
        unsafe { geteuid() }
    }

    /// Ruby's `rb_group_member`.
    pub fn group_member(gid: u32) -> bool {
        // SAFETY: `getgid`/`getegid` take no arguments and cannot fail.
        if unsafe { getgid() } == gid || unsafe { getegid() } == gid {
            return true;
        }
        // SAFETY: a zero size only asks for the count.
        let n = unsafe { getgroups(0, std::ptr::null_mut()) };
        if n <= 0 {
            return false;
        }
        let mut groups = vec![0u32; n as usize];
        // SAFETY: `groups` has room for `n` entries.
        let n = unsafe { getgroups(n, groups.as_mut_ptr()) };
        n > 0 && groups[..n as usize].contains(&gid)
    }
}
