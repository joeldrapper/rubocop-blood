//! Path display as upstream's `PathUtil` and Ruby's `Pathname` do it, on
//! the path's bytes.

use std::borrow::Cow;
use std::path::Path;

/// The bytes of a path, as Ruby holds them.
pub fn bytes(p: &Path) -> Cow<'_, [u8]> {
    #[cfg(unix)]
    {
        use std::os::unix::ffi::OsStrExt;
        Cow::Borrowed(p.as_os_str().as_bytes())
    }
    #[cfg(not(unix))]
    {
        match p.to_string_lossy() {
            Cow::Borrowed(s) => Cow::Borrowed(s.as_bytes()),
            Cow::Owned(s) => Cow::Owned(s.into_bytes()),
        }
    }
}

/// `PathUtil.smart_path`: a path under `pwd` relative to it, else as is.
///
/// Upstream quirk reproduced: "under" is a string prefix test, and the
/// relative path drops the character after the prefix, so with pwd `/a/b`,
/// `/a/bcd/x.rb` shows as `d/x.rb`.
pub fn smart_path<'a>(path: &'a Path, pwd: &Path) -> Cow<'a, [u8]> {
    let p = bytes(path);
    let base = bytes(pwd);
    if !p.starts_with(&base) {
        return p;
    }
    // relative_path: path[base.length + 1, path.length - base.length - 1]
    let start = base.len() + 1;
    if start > p.len() {
        // Ruby's String#[] gives nil past the end; smart_path would then
        // return nil. Only for path == pwd, which is never a file.
        return Cow::Owned(Vec::new());
    }
    match p {
        Cow::Borrowed(b) => Cow::Borrowed(&b[start..]),
        Cow::Owned(b) => Cow::Owned(b[start..].to_vec()),
    }
}

/// Lexical `Pathname#cleanpath` components of an absolute or relative path.
fn components(p: &[u8]) -> (bool, Vec<&[u8]>) {
    let absolute = p.first() == Some(&b'/');
    let mut out: Vec<&[u8]> = Vec::new();
    for c in p.split(|&b| b == b'/') {
        match c {
            b"" | b"." => {}
            b".." => {
                if out.last().is_some_and(|l| *l != b"..") {
                    out.pop();
                } else if !absolute {
                    out.push(c);
                }
            }
            _ => out.push(c),
        }
    }
    (absolute, out)
}

/// `Pathname.new(path).relative_path_from(Pathname.new(base))` for two
/// absolute paths (or two relative ones).
pub fn relative_path_from(path: &[u8], base: &[u8]) -> Vec<u8> {
    let (_, p) = components(path);
    let (_, b) = components(base);
    let common = p.iter().zip(&b).take_while(|(x, y)| x == y).count();
    let mut parts: Vec<&[u8]> = vec![b".."; b.len() - common];
    parts.extend_from_slice(&p[common..]);
    if parts.is_empty() {
        return b".".to_vec();
    }
    parts.join(&b'/')
}

/// `Pathname#<=>`: byte order with `/` sorting before every other byte.
pub fn pathname_cmp(a: &[u8], b: &[u8]) -> std::cmp::Ordering {
    let key = |c: u8| if c == b'/' { 0u8 } else { c };
    a.iter().map(|&c| key(c)).cmp(b.iter().map(|&c| key(c)))
}

#[cfg(test)]
mod tests {
    use super::*;
    use std::path::Path;

    #[test]
    fn smart_paths() {
        let pwd = Path::new("/home/u/proj");
        assert_eq!(
            &*smart_path(Path::new("/home/u/proj/a/b.rb"), pwd),
            b"a/b.rb"
        );
        assert_eq!(
            &*smart_path(Path::new("/elsewhere/b.rb"), pwd),
            b"/elsewhere/b.rb"
        );
        // Upstream quirk: string prefix.
        assert_eq!(&*smart_path(Path::new("/home/u/projx/b.rb"), pwd), b"/b.rb");
        assert_eq!(
            &*smart_path(Path::new("/etc/x.rb"), Path::new("/")),
            b"tc/x.rb"
        );
    }

    #[test]
    fn relative_paths() {
        assert_eq!(relative_path_from(b"/a/b/c.rb", b"/a"), b"b/c.rb");
        assert_eq!(relative_path_from(b"/x/c.rb", b"/a/b"), b"../../x/c.rb");
        assert_eq!(relative_path_from(b"/a", b"/a/"), b".");
    }

    #[test]
    fn pathname_order() {
        assert_eq!(pathname_cmp(b"a/b", b"a-b"), std::cmp::Ordering::Less);
        assert_eq!(pathname_cmp(b"ab", b"a-b"), std::cmp::Ordering::Greater);
    }
}
