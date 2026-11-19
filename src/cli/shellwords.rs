//! `Shellwords.split` from Ruby 3.3's standard library, which upstream uses
//! to read default arguments from `RUBOCOP_OPTS` and the `.rubocop` file.

/// Ruby's `\s`: space, \t, \n, \v, \f, \r.
fn is_space(c: char) -> bool {
    matches!(c, ' ' | '\t' | '\n' | '\u{0b}' | '\u{0c}' | '\r')
}

/// Splits `line` the way `Shellwords.shellsplit` does. The error is the
/// message of the `ArgumentError` Ruby raises (`Unmatched quote: "..."`).
pub fn split(line: &str) -> Result<Vec<String>, String> {
    let chars: Vec<char> = line.chars().collect();
    let mut words = Vec::new();
    let mut field = String::new();
    let mut pos = 0;
    // line.scan(/\G\s*(?>([^\s\\\'\"]+)|'([^\']*)'|"((?:[^\"\\]|\\.)*)"|(\\.?)|(\S))(\s|\z)?/m)
    loop {
        let mut p = pos;
        while p < chars.len() && is_space(chars[p]) {
            p += 1;
        }
        if p >= chars.len() {
            break;
        }
        let c = chars[p];
        let piece: String;
        if !is_space(c) && c != '\\' && c != '\'' && c != '"' {
            let start = p;
            while p < chars.len() && !matches!(chars[p], '\\' | '\'' | '"') && !is_space(chars[p]) {
                p += 1;
            }
            piece = chars[start..p].iter().collect();
        } else if c == '\'' && chars[p + 1..].contains(&'\'') {
            let start = p + 1;
            let end = start + chars[start..].iter().position(|&x| x == '\'').unwrap();
            piece = chars[start..end].iter().collect();
            p = end + 1;
        } else if let Some((content, end)) = (c == '"').then(|| double_quoted(&chars, p)).flatten()
        {
            piece = unescape_dq(&content);
            p = end;
        } else if c == '\\' {
            // (\\.?) then esc.gsub(/\\(.)/, '\1'), where `.` does not match "\n".
            let next = chars.get(p + 1).copied();
            p += 1 + next.is_some() as usize;
            piece = match next {
                Some(n) if n != '\n' => n.to_string(),
                Some(n) => format!("\\{n}"),
                None => "\\".to_string(),
            };
        } else {
            return Err(format!("Unmatched quote: {}", ruby_inspect(line)));
        }
        field.push_str(&piece);
        // (\s|\z)?
        if p >= chars.len() {
            words.push(std::mem::take(&mut field));
        } else if is_space(chars[p]) {
            p += 1;
            words.push(std::mem::take(&mut field));
        }
        pos = p;
    }
    Ok(words)
}

/// `"((?:[^\"\\]|\\.)*)"` starting at the quote at `p`; returns the content
/// and the index after the closing quote.
fn double_quoted(chars: &[char], p: usize) -> Option<(String, usize)> {
    let mut i = p + 1;
    let mut content = String::new();
    while i < chars.len() {
        match chars[i] {
            '"' => return Some((content, i + 1)),
            '\\' => {
                let n = *chars.get(i + 1)?;
                content.push('\\');
                content.push(n);
                i += 2;
            }
            c => {
                content.push(c);
                i += 1;
            }
        }
    }
    None
}

/// `dq.gsub(/\\([$`"\\\n])/, '\1')`
fn unescape_dq(s: &str) -> String {
    let mut out = String::new();
    let mut it = s.chars().peekable();
    while let Some(c) = it.next() {
        if c == '\\'
            && let Some(&n) = it.peek()
            && matches!(n, '$' | '`' | '"' | '\\' | '\n')
        {
            out.push(n);
            it.next();
            continue;
        }
        out.push(c);
    }
    out
}

/// `String#inspect` for a UTF-8 string.
pub fn ruby_inspect(s: &str) -> String {
    let mut out = String::from("\"");
    let mut it = s.chars().peekable();
    while let Some(c) = it.next() {
        match c {
            '"' => out.push_str("\\\""),
            '\\' => out.push_str("\\\\"),
            '\n' => out.push_str("\\n"),
            '\t' => out.push_str("\\t"),
            '\r' => out.push_str("\\r"),
            '\u{0c}' => out.push_str("\\f"),
            '\u{0b}' => out.push_str("\\v"),
            '\u{07}' => out.push_str("\\a"),
            '\u{08}' => out.push_str("\\b"),
            '\u{1b}' => out.push_str("\\e"),
            '#' if matches!(it.peek(), Some('{' | '$' | '@')) => out.push_str("\\#"),
            c if (c as u32) < 0x20 || c as u32 == 0x7f => {
                out.push_str(&format!("\\x{:02X}", c as u32))
            }
            c => out.push(c),
        }
    }
    out.push('"');
    out
}

#[cfg(test)]
mod tests {
    use super::*;

    fn s(v: &[&str]) -> Vec<String> {
        v.iter().map(|x| x.to_string()).collect()
    }

    #[test]
    fn splits_like_ruby() {
        assert_eq!(split("").unwrap(), Vec::<String>::new());
        assert_eq!(split("  -a  -b ").unwrap(), s(&["-a", "-b"]));
        assert_eq!(split("a'b c'd").unwrap(), s(&["ab cd"]));
        assert_eq!(
            split(r#""a\"b" '\n' x\ y"#).unwrap(),
            s(&["a\"b", "\\n", "x y"])
        );
        assert_eq!(split("''").unwrap(), s(&[""]));
        assert_eq!(split(r#""\$\q""#).unwrap(), s(&["$\\q"]));
        assert_eq!(split("a\\").unwrap(), s(&["a\\"]));
        assert_eq!(
            split("-v '").unwrap_err(),
            "Unmatched quote: \"-v '\"".to_string()
        );
    }
}
