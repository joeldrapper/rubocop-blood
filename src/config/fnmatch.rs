//! `File.fnmatch?` and `Dir.glob`, ported from Ruby 3.3's `dir.c`
//! (UTF-8 paths, no case folding: the flags RuboCop uses).

use crate::rstring::{fs_path, sorted_names};
use std::fs;

pub const FNM_NOESCAPE: u32 = 0x01;
pub const FNM_PATHNAME: u32 = 0x02;
pub const FNM_DOTMATCH: u32 = 0x04;
pub const FNM_EXTGLOB: u32 = 0x10;

fn char_len(b: &[u8], i: usize) -> usize {
    let c = b[i];
    let n = if c < 0x80 {
        1
    } else if c >> 5 == 0b110 {
        2
    } else if c >> 4 == 0b1110 {
        3
    } else if c >> 3 == 0b11110 {
        4
    } else {
        1
    };
    n.min(b.len() - i).max(1)
}

fn codepoint(b: &[u8], i: usize) -> u32 {
    let n = char_len(b, i);
    match std::str::from_utf8(&b[i..i + n]) {
        Ok(s) => s.chars().next().map(|c| c as u32).unwrap_or(0),
        Err(_) => b[i] as u32,
    }
}

fn at(b: &[u8], i: usize) -> u8 {
    b.get(i).copied().unwrap_or(0)
}

/// `bracket()`: returns the index after `]` on a match.
fn bracket(p: &[u8], mut pi: usize, s: &[u8], si: usize, flags: u32) -> Option<usize> {
    let escape = flags & FNM_NOESCAPE == 0;
    let pend = p.len();
    let mut ok = false;
    let mut not = false;
    if pi >= pend {
        return None;
    }
    if p[pi] == b'!' || p[pi] == b'^' {
        not = true;
        pi += 1;
    }
    while at(p, pi) != b']' {
        let mut t1 = pi;
        if escape && at(p, t1) == b'\\' {
            t1 += 1;
        }
        if at(p, t1) == 0 {
            return None;
        }
        let r = char_len(p, t1);
        pi = t1 + r;
        if pi >= pend {
            return None;
        }
        if p[pi] == b'-' && at(p, pi + 1) != b']' {
            let mut t2 = pi + 1;
            if escape && at(p, t2) == b'\\' {
                t2 += 1;
            }
            if at(p, t2) == 0 {
                return None;
            }
            let r2 = char_len(p, t2);
            pi = t2 + r2;
            if ok {
                continue;
            }
            if (r <= s.len() - si && p[t1..t1 + r] == s[si..si + r])
                || (r2 <= s.len() - si && p[t2..t2 + r2] == s[si..si + r2])
            {
                ok = true;
                continue;
            }
            let c1 = codepoint(s, si);
            let c2 = codepoint(p, t1);
            if c1 < c2 {
                continue;
            }
            let c2 = codepoint(p, t2);
            if c1 > c2 {
                continue;
            }
        } else {
            if ok {
                continue;
            }
            if r <= s.len() - si && p[t1..t1 + r] == s[si..si + r] {
                ok = true;
                continue;
            }
            continue;
        }
        ok = true;
    }
    if ok == not { None } else { Some(pi + 1) }
}

/// `fnmatch_helper()`: matches one path segment (or the whole string
/// without FNM_PATHNAME). Returns (matched, p, s) with the positions reached.
fn helper(p: &[u8], mut pi: usize, s: &[u8], mut si: usize, flags: u32) -> (bool, usize, usize) {
    let period = flags & FNM_DOTMATCH == 0;
    let pathname = flags & FNM_PATHNAME != 0;
    let escape = flags & FNM_NOESCAPE == 0;
    let isend = |b: &[u8], i: usize| at(b, i) == 0 || (pathname && at(b, i) == b'/');
    let unescape = |i: usize| {
        if escape && at(p, i) == b'\\' {
            i + 1
        } else {
            i
        }
    };
    let mut ptmp: Option<usize> = None;
    let mut stmp: Option<usize> = None;

    if period && at(s, si) == b'.' && at(p, unescape(pi)) != b'.' {
        return (false, pi, si);
    }
    loop {
        let mut failed = false;
        match at(p, pi) {
            b'*' => {
                while at(p, pi) == b'*' {
                    pi += 1;
                }
                if isend(p, unescape(pi)) {
                    pi = unescape(pi);
                    return (true, pi, si);
                }
                if isend(s, si) {
                    return (false, pi, si);
                }
                ptmp = Some(pi);
                stmp = Some(si);
                continue;
            }
            b'?' => {
                if isend(s, si) {
                    return (false, pi, si);
                }
                pi += 1;
                si += char_len(s, si);
                continue;
            }
            b'[' => {
                if isend(s, si) {
                    return (false, pi, si);
                }
                if let Some(t) = bracket(p, pi + 1, s, si, flags) {
                    pi = t;
                    si += char_len(s, si);
                    continue;
                }
                failed = true;
            }
            _ => {}
        }
        if !failed {
            pi = unescape(pi);
            if isend(s, si) {
                return (isend(p, pi), pi, si);
            }
            if isend(p, pi) {
                failed = true;
            } else {
                let r = char_len(p, pi);
                if r <= s.len() - si && p[pi..pi + r] == s[si..si + r] {
                    pi += r;
                    si += r;
                    continue;
                }
                failed = true;
            }
        }
        if failed {
            if let (Some(pt), Some(st)) = (ptmp, stmp) {
                pi = pt;
                let st = st + char_len(s, st);
                stmp = Some(st);
                si = st;
                continue;
            }
            return (false, pi, si);
        }
    }
}

fn fnmatch_bytes(p: &[u8], s: &[u8], flags: u32) -> bool {
    // A match ends with the pattern's literal tail (after its last
    // wildcard, bracket, escape or slash): most patterns (`**/*.rb`) fail
    // on that alone, without the walk below.
    let tail = p.len()
        - p.iter()
            .rev()
            .take_while(|&&b| !matches!(b, b'*' | b'?' | b'[' | b']' | b'\\' | b'{' | b'}' | b'/'))
            .count();
    if !s.ends_with(&p[tail..]) {
        return false;
    }
    let period = flags & FNM_DOTMATCH == 0;
    let pathname = flags & FNM_PATHNAME != 0;
    if !pathname {
        return helper(p, 0, s, 0, flags).0;
    }
    let mut pi = 0;
    let mut si = 0;
    let mut ptmp: Option<usize> = None;
    let mut stmp: Option<usize> = None;
    loop {
        if at(p, pi) == b'*' && at(p, pi + 1) == b'*' && at(p, pi + 2) == b'/' {
            while at(p, pi) == b'*' && at(p, pi + 1) == b'*' && at(p, pi + 2) == b'/' {
                pi += 3;
            }
            ptmp = Some(pi);
            stmp = Some(si);
        }
        let (ok, np, ns) = helper(p, pi, s, si, flags);
        pi = np;
        si = ns;
        if ok {
            while at(s, si) != 0 && at(s, si) != b'/' {
                si += char_len(s, si);
            }
            if at(p, pi) != 0 && at(s, si) != 0 {
                pi += 1;
                si += 1;
                continue;
            }
            if at(p, pi) == 0 && at(s, si) == 0 {
                return true;
            }
        }
        // failed: try next recursion
        if let (Some(pt), Some(st)) = (ptmp, stmp)
            && !(period && at(s, st) == b'.')
        {
            let mut st = st;
            while at(s, st) != 0 && at(s, st) != b'/' {
                st += char_len(s, st);
            }
            if at(s, st) != 0 {
                pi = pt;
                st += 1;
                stmp = Some(st);
                si = st;
                continue;
            }
        }
        return false;
    }
}

/// `ruby_brace_expand()`: calls `f` on every expansion until it returns
/// true. A pattern with an unbalanced `{` expands to nothing.
pub fn brace_expand(pattern: &str, flags: u32, f: &mut dyn FnMut(&str) -> bool) -> bool {
    let escape = flags & FNM_NOESCAPE == 0;
    let b = pattern.as_bytes();
    let mut lbrace: Option<usize> = None;
    let mut rbrace: Option<usize> = None;
    let mut nest = 0i32;
    let mut i = 0;
    while i < b.len() {
        if b[i] == b'{' {
            if nest == 0 {
                lbrace = Some(i);
            }
            nest += 1;
        }
        if b[i] == b'}' && lbrace.is_some() {
            nest -= 1;
            if nest == 0 {
                rbrace = Some(i);
                break;
            }
        }
        if b[i] == b'\\' && escape {
            i += 1;
            if i >= b.len() {
                break;
            }
        }
        i += char_len(b, i);
    }
    match (lbrace, rbrace) {
        (Some(l), Some(r)) => {
            let prefix = &b[..l];
            let suffix = &b[r + 1..];
            let mut p = l;
            while p < r {
                p += 1;
                let t = p;
                let mut nest = 0i32;
                while p < r && !(b[p] == b',' && nest == 0) {
                    if b[p] == b'{' {
                        nest += 1;
                    }
                    if b[p] == b'}' {
                        nest -= 1;
                    }
                    if b[p] == b'\\' && escape {
                        p += 1;
                        if p == r {
                            break;
                        }
                    }
                    p += char_len(b, p);
                }
                let mut buf = Vec::with_capacity(b.len());
                buf.extend_from_slice(prefix);
                buf.extend_from_slice(&b[t..p.min(r)]);
                buf.extend_from_slice(suffix);
                let s = String::from_utf8_lossy(&buf).into_owned();
                if brace_expand(&s, flags, f) {
                    return true;
                }
            }
            false
        }
        (None, None) => f(pattern),
        _ => false,
    }
}

/// `File.fnmatch?(pattern, path, flags)`.
pub fn fnmatch(pattern: &str, path: &str, flags: u32) -> bool {
    if flags & FNM_EXTGLOB != 0 && pattern.contains('{') {
        expansions(pattern, flags)
            .iter()
            .any(|p| fnmatch_bytes(p.as_bytes(), path.as_bytes(), flags))
    } else {
        fnmatch_bytes(pattern.as_bytes(), path.as_bytes(), flags)
    }
}

/// Every expansion of a pattern's braces ([`brace_expand`]), in order,
/// remembered per thread: discovery and the runner match the same few
/// configuration patterns against every file.
fn expansions(pattern: &str, flags: u32) -> std::rc::Rc<Vec<String>> {
    use std::cell::RefCell;
    use std::collections::HashMap;
    use std::rc::Rc;
    // By flags, then by pattern.
    type Cache = Vec<(u32, HashMap<String, Rc<Vec<String>>>)>;
    thread_local! {
        static CACHE: RefCell<Cache> = const { RefCell::new(Vec::new()) };
    }
    let cached = CACHE.with(|c| {
        c.borrow()
            .iter()
            .find(|(f, _)| *f == flags)
            .and_then(|(_, m)| m.get(pattern).cloned())
    });
    if let Some(e) = cached {
        return e;
    }
    let mut all = vec![];
    brace_expand(pattern, flags, &mut |p| {
        all.push(p.to_string());
        false
    });
    let all = Rc::new(all);
    CACHE.with(|c| {
        let mut c = c.borrow_mut();
        let i = match c.iter().position(|(f, _)| *f == flags) {
            Some(i) => i,
            None => {
                c.push((flags, HashMap::new()));
                c.len() - 1
            }
        };
        c[i].1.insert(pattern.to_string(), all.clone());
    });
    all
}

fn has_magic(seg: &str, flags: u32) -> bool {
    let escape = flags & FNM_NOESCAPE == 0;
    let b = seg.as_bytes();
    let mut i = 0;
    while i < b.len() {
        match b[i] {
            b'*' | b'?' | b'[' => return true,
            b'\\' if escape => i += 1,
            _ => {}
        }
        i += 1;
    }
    false
}

fn remove_backslashes(seg: &str, flags: u32) -> String {
    if flags & FNM_NOESCAPE != 0 {
        return seg.to_string();
    }
    let mut out = String::new();
    let mut chars = seg.chars();
    while let Some(c) = chars.next() {
        if c == '\\' {
            if let Some(n) = chars.next() {
                out.push(n);
            }
        } else {
            out.push(c);
        }
    }
    out
}

fn sorted_entries(dir: &str) -> Vec<String> {
    let path = if dir.is_empty() { "." } else { dir };
    match fs::read_dir(fs_path(path)) {
        Ok(rd) => sorted_names(rd.filter_map(|e| e.ok()).map(|e| e.file_name()).collect()),
        Err(_) => vec![],
    }
}

fn join(base: &str, name: &str) -> String {
    if base.is_empty() {
        name.to_string()
    } else if base.ends_with('/') {
        format!("{base}{name}")
    } else {
        format!("{base}/{name}")
    }
}

fn is_dir(path: &str) -> bool {
    fs::metadata(fs_path(if path.is_empty() { "." } else { path }))
        .map(|m| m.is_dir())
        .unwrap_or(false)
}

fn is_real_dir(path: &str) -> bool {
    fs::symlink_metadata(fs_path(path))
        .map(|m| m.is_dir())
        .unwrap_or(false)
}

fn exists(path: &str) -> bool {
    fs::symlink_metadata(fs_path(path)).is_ok()
}

/// `Dir.glob(pattern, flags)`: results in Ruby's order (depth first, each
/// directory's entries sorted bytewise), relative patterns relative to the
/// process's working directory. `**/` neither follows symlinks nor enters
/// hidden directories without FNM_DOTMATCH.
pub fn glob(pattern: &str, flags: u32) -> Vec<String> {
    glob_from("", pattern, flags)
}

/// `Dir.glob` with relative patterns resolved against `cwd` (results stay
/// relative, as Ruby returns them).
pub fn glob_from(cwd: &str, pattern: &str, flags: u32) -> Vec<String> {
    let mut out = vec![];
    let fs = Fs { cwd };
    brace_expand(pattern, flags & !FNM_EXTGLOB, &mut |p| {
        glob_one(&fs, p, flags, &mut out);
        false
    });
    out
}

struct Fs<'a> {
    cwd: &'a str,
}

impl Fs<'_> {
    fn real(&self, path: &str) -> String {
        if path.starts_with('/') || self.cwd.is_empty() {
            if path.is_empty() {
                ".".into()
            } else {
                path.to_string()
            }
        } else if path.is_empty() {
            self.cwd.to_string()
        } else {
            format!("{}/{}", self.cwd, path)
        }
    }
    fn entries(&self, dir: &str) -> Vec<String> {
        sorted_entries(&self.real(dir))
    }
    fn is_dir(&self, p: &str) -> bool {
        is_dir(&self.real(p))
    }
    fn is_real_dir(&self, p: &str) -> bool {
        is_real_dir(&self.real(p))
    }
    fn exists(&self, p: &str) -> bool {
        exists(&self.real(p))
    }
}

fn glob_one(fs: &Fs, pattern: &str, flags: u32, out: &mut Vec<String>) {
    let (root, rest) = if let Some(r) = pattern.strip_prefix('/') {
        ("/".to_string(), r)
    } else {
        (String::new(), pattern)
    };
    let dir_only = rest.ends_with('/') && !rest.is_empty();
    let segs: Vec<&str> = rest.split('/').filter(|s| !s.is_empty()).collect();
    if segs.is_empty() {
        if !root.is_empty() {
            out.push(root);
        }
        return;
    }
    walk(fs, &root, &segs, flags, dir_only, out);
}

fn walk(fs: &Fs, base: &str, segs: &[&str], flags: u32, dir_only: bool, out: &mut Vec<String>) {
    let Some((&seg, rest)) = segs.split_first() else {
        return;
    };
    let last = rest.is_empty();
    let dotmatch = flags & FNM_DOTMATCH != 0;
    if seg == "**" && !last {
        // Zero directories, then each subdirectory recursively.
        walk(fs, base, rest, flags, dir_only, out);
        for name in fs.entries(base) {
            if name == "." || name == ".." || (!dotmatch && name.starts_with('.')) {
                continue;
            }
            let path = join(base, &name);
            if fs.is_real_dir(&path) {
                walk(fs, &path, segs, flags, dir_only, out);
            }
        }
        return;
    }
    if !has_magic(seg, flags) {
        let name = remove_backslashes(seg, flags);
        let path = join(base, &name);
        if last {
            if dir_only {
                if fs.is_dir(&path) {
                    out.push(format!("{path}/"));
                }
            } else if fs.exists(&path) {
                out.push(path);
            }
        } else if fs.is_dir(&path) {
            walk(fs, &path, rest, flags, dir_only, out);
        }
        return;
    }
    if !fs.is_dir(base) {
        return;
    }
    let seg_flags = (flags & !FNM_EXTGLOB) | FNM_PATHNAME;
    for name in fs.entries(base) {
        if name == ".." {
            continue;
        }
        if name == "." && !(dotmatch && last) {
            continue;
        }
        if !fnmatch(seg, &name, seg_flags) {
            continue;
        }
        let path = join(base, &name);
        if last {
            if dir_only {
                if fs.is_dir(&path) {
                    out.push(format!("{path}/"));
                }
            } else {
                out.push(path);
            }
        } else if fs.is_dir(&path) {
            walk(fs, &path, rest, flags, dir_only, out);
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    const F: u32 = FNM_PATHNAME | FNM_EXTGLOB;

    #[test]
    fn fnmatch_like_ruby() {
        assert!(fnmatch("**/*.rb", "a/b/c.rb", F));
        assert!(fnmatch("**/*.rb", "c.rb", F));
        assert!(!fnmatch("*.rb", "a/c.rb", F));
        assert!(fnmatch("*.rb", "a/c.rb", 0));
        assert!(!fnmatch("**/*.rb", "a/.b/c.rb", F));
        assert!(fnmatch("**/*.rb", "a/.b/c.rb", F | FNM_DOTMATCH));
        assert!(!fnmatch("*", ".hidden", F));
        assert!(fnmatch("{a,b}/*.rb", "b/x.rb", F));
        assert!(!fnmatch("{a,b/*.rb", "b/x.rb", F));
        assert!(fnmatch(
            "/r/{vendor/**/*,tmp/**/*}",
            "/r/vendor/",
            F | FNM_DOTMATCH
        ));
        assert!(fnmatch("/r/vendor/**/*", "/r/vendor/x/y.rb", F));
        assert!(fnmatch("[a-c]x", "bx", F));
        assert!(!fnmatch("[!a-c]x", "bx", F));
        assert!(fnmatch("**/Gemfile", "Gemfile", F));
        assert!(fnmatch("vendor/**/*", "vendor/a", F));
        assert!(fnmatch("a\\*b", "a*b", F));
        assert!(fnmatch("**/*.{rb,rake}", "lib/x.rake", F));
        assert!(fnmatch("{}x", "x", F));
    }
}
