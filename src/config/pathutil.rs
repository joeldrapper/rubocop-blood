//! Ruby's path string functions (`File.expand_path`, `File.dirname`,
//! `File.basename`, `File.extname`, `Pathname#relative_path_from`) and
//! RuboCop's `PathUtil`, on `/`-separated UTF-8 strings.

use super::fnmatch::{FNM_DOTMATCH, FNM_EXTGLOB, FNM_PATHNAME, fnmatch};
use super::value::Value;

/// The process environment path functions depend on: `Dir.pwd` (cached for
/// the run, as `PathUtil.pwd` is) and `$HOME`.
#[derive(Clone, Debug)]
pub struct Env {
    pub cwd: String,
    pub home: Option<String>,
}

fn normalize_abs(path: &str) -> String {
    let mut parts: Vec<&str> = vec![];
    for seg in path.split('/') {
        match seg {
            "" | "." => {}
            ".." => {
                parts.pop();
            }
            s => parts.push(s),
        }
    }
    format!("/{}", parts.join("/"))
}

impl Env {
    /// `File.expand_path(path)`.
    pub fn expand(&self, path: &str) -> String {
        self.expand_from(path, None)
    }

    /// `File.expand_path(path, dir)`.
    pub fn expand_from(&self, path: &str, dir: Option<&str>) -> String {
        if let Some(rest) = path.strip_prefix('~')
            && (rest.is_empty() || rest.starts_with('/'))
            && let Some(home) = &self.home
        {
            return normalize_abs(&format!("{home}/{rest}"));
        }
        if path.starts_with('/') {
            return normalize_abs(path);
        }
        let base = match dir {
            Some(d) => self.expand(d),
            None => self.cwd.clone(),
        };
        normalize_abs(&format!("{base}/{path}"))
    }

    /// `PathUtil.relative_path(path, base_dir)`.
    pub fn relative_path(&self, path: &str, base_dir: &str) -> String {
        if let Some(rest) = path.strip_prefix(base_dir) {
            // Upstream cuts the prefix and one more character, so
            // `/a/bc` relative to `/a/b` is `c` (upstream quirk), and the
            // base itself is nil in Ruby (empty here).
            return rest.chars().skip(1).collect();
        }
        let abs = self.expand(path);
        relative_path_from(&abs, base_dir).unwrap_or_else(|| path.to_string())
    }

    /// `PathUtil.relative_path(path)`, relative to the working directory.
    pub fn relative_to_pwd(&self, path: &str) -> String {
        self.relative_path(path, &self.cwd)
    }

    /// `PathUtil.smart_path`: relative to the working directory when inside it.
    pub fn smart_path(&self, path: &str) -> String {
        if path.starts_with(&self.cwd) {
            self.relative_path(path, &self.cwd)
        } else {
            path.to_string()
        }
    }
}

fn clean_components(p: &str) -> Vec<&str> {
    let mut parts: Vec<&str> = vec![];
    for seg in p.split('/') {
        match seg {
            "" | "." => {}
            ".." => {
                if matches!(parts.last(), Some(l) if *l != "..") {
                    parts.pop();
                } else if !p.starts_with('/') {
                    parts.push("..");
                }
            }
            s => parts.push(s),
        }
    }
    parts
}

/// `Pathname.new(dest).relative_path_from(Pathname.new(base))`; `None` for
/// Ruby's ArgumentError (different prefixes, or `..` left in the base).
pub fn relative_path_from(dest: &str, base: &str) -> Option<String> {
    if dest.starts_with('/') != base.starts_with('/') {
        return None;
    }
    let d = clean_components(dest);
    let b = clean_components(base);
    let mut i = 0;
    while i < d.len() && i < b.len() && d[i] == b[i] {
        i += 1;
    }
    if b[i..].contains(&"..") {
        return None;
    }
    let mut out: Vec<&str> = vec![".."; b.len() - i];
    out.extend_from_slice(&d[i..]);
    if out.is_empty() {
        Some(".".into())
    } else {
        Some(out.join("/"))
    }
}

/// `File.dirname`.
pub fn dirname(path: &str) -> String {
    let trimmed = path.trim_end_matches('/');
    if trimmed.is_empty() {
        return if path.starts_with('/') {
            "/".into()
        } else {
            ".".into()
        };
    }
    match trimmed.rfind('/') {
        None => ".".into(),
        Some(i) => {
            let d = trimmed[..i].trim_end_matches('/');
            if d.is_empty() {
                "/".into()
            } else {
                d.to_string()
            }
        }
    }
}

/// `File.basename`.
pub fn basename(path: &str) -> String {
    let trimmed = path.trim_end_matches('/');
    if trimmed.is_empty() {
        return if path.starts_with('/') {
            "/".into()
        } else {
            String::new()
        };
    }
    match trimmed.rfind('/') {
        None => trimmed.to_string(),
        Some(i) => trimmed[i + 1..].to_string(),
    }
}

/// `File.extname` (non-Windows: `foo.` is `.`, leading dots are not an
/// extension).
pub fn extname(path: &str) -> String {
    let name = basename(path);
    let rest = name.trim_start_matches('.');
    let offset = name.len() - rest.len();
    match rest.rfind('.') {
        None => String::new(),
        Some(i) => {
            let e = offset + i;
            if e == 0 {
                String::new()
            } else {
                name[e..].to_string()
            }
        }
    }
}

/// `File.join` of two parts.
pub fn join(a: &str, b: &str) -> String {
    if a.is_empty() {
        return b.to_string();
    }
    match (a.ends_with('/'), b.starts_with('/')) {
        (true, true) => format!("{}{}", a, &b[1..]),
        (false, false) => format!("{a}/{b}"),
        _ => format!("{a}{b}"),
    }
}

/// `PathUtil.absolute?`.
pub fn is_absolute(path: &str) -> bool {
    let b = path.as_bytes();
    if b.first() == Some(&b'/') {
        return true;
    }
    b.len() >= 3 && b[0].is_ascii_alphabetic() && b[1] == b':' && b[2] == b'/'
}

/// `PathUtil.glob?`.
pub fn is_glob(path: &str) -> bool {
    path.contains(['*', '{', '[', '?'])
}

/// `PathUtil.remote_file?`.
pub fn is_remote(uri: &str) -> bool {
    uri.starts_with("http://") || uri.starts_with("https://")
}

/// `PathUtil.match_path?`. Patterns other than strings and regexps match
/// nothing.
///
/// `path` is [`crate::rstring::os_text`]-spelled. A pattern holding a
/// private-use character in U+F700..U+F7FF is spelled the same way to match
/// it, and a regexp matches the path's own text.
pub fn match_path(env: &Env, pattern: &Value, path: &str) -> bool {
    match pattern {
        Value::Str(p) => {
            let mut pattern = if p.chars().any(crate::rstring::is_raw) {
                crate::rstring::spell(p.as_bytes())
            } else {
                p.clone()
            };
            let matches = if pattern == path {
                true
            } else if is_glob(&pattern) {
                if pattern.starts_with("..") {
                    pattern = env.expand(&pattern);
                }
                fnmatch(&pattern, path, FNM_PATHNAME | FNM_EXTGLOB)
            } else {
                false
            };
            matches || hidden_file_in_not_hidden_dir(&pattern, path)
        }
        Value::Regexp(r) => match crate::rstring::unspell(path) {
            std::borrow::Cow::Borrowed(_) => r.is_match(path),
            std::borrow::Cow::Owned(bytes) => r.is_match(&String::from_utf8_lossy(&bytes)),
        },
        _ => false,
    }
}

fn hidden_file_in_not_hidden_dir(pattern: &str, path: &str) -> bool {
    hidden_file(path)
        && fnmatch(pattern, path, FNM_PATHNAME | FNM_EXTGLOB | FNM_DOTMATCH)
        && !hidden_dir(path)
}

/// `PathUtil.hidden_file?`.
pub fn hidden_file(path: &str) -> bool {
    maybe_hidden_file(path) && basename(path).starts_with('.')
}

fn maybe_hidden_file(path: &str) -> bool {
    if !path.contains("/.") {
        return false;
    }
    let Some(sep) = path.rfind('/') else {
        return false;
    };
    path[sep + 1..].find('.') == Some(0)
}

/// `PathUtil.hidden_dir?`.
pub fn hidden_dir(path: &str) -> bool {
    dirname(path).split('/').any(|d| d.starts_with('.'))
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn ruby_path_functions() {
        let env = Env {
            cwd: "/w".into(),
            home: Some("/h".into()),
        };
        assert_eq!(env.expand("a/../b/./c/"), "/w/b/c");
        assert_eq!(env.expand("~/x"), "/h/x");
        assert_eq!(env.expand_from("x", Some("/a/b")), "/a/b/x");
        assert_eq!(env.expand("/.."), "/");
        assert_eq!(dirname("/a/b/"), "/a");
        assert_eq!(dirname("a"), ".");
        assert_eq!(dirname("/a"), "/");
        assert_eq!(basename("/a/b.rb"), "b.rb");
        assert_eq!(extname("foo."), ".");
        assert_eq!(extname(".bashrc"), "");
        assert_eq!(extname("..rb"), "");
        assert_eq!(extname(".a.rb"), ".rb");
        assert_eq!(extname("a.b."), ".");
        assert_eq!(extname("Gemfile"), "");
        assert_eq!(env.relative_path("/w/a/b", "/w"), "a/b");
        assert_eq!(env.relative_path("/x/y", "/w/z"), "../../x/y");
        assert_eq!(env.relative_path("/w", "/w"), "");
        assert!(hidden_file("a/.b"));
        assert!(!hidden_file(".b"));
        assert!(hidden_dir("a/.b/c"));
    }
}
