//! The bits of the `rainbow` gem (3.1.1) that the CLI's messages go through.

/// SGR codes upstream uses on CLI messages.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Sgr {
    Bright,
    Red,
    Yellow,
}

impl Sgr {
    fn code(self) -> &'static str {
        match self {
            Sgr::Bright => "1",
            Sgr::Red => "31",
            Sgr::Yellow => "33",
        }
    }
}

/// `Rainbow(s).<color>` when `enabled`, else `s` unchanged.
pub fn paint(enabled: bool, s: &str, sgr: Sgr) -> String {
    if enabled {
        wrap_with_sgr(s, sgr.code())
    } else {
        s.to_string()
    }
}

/// `Rainbow::StringUtils.wrap_with_sgr`: the new code goes after any codes
/// the string already starts with, and the reset is only added once.
pub fn wrap_with_sgr(s: &str, code: &str) -> String {
    let bytes = s.as_bytes();
    let mut i = 0;
    // `/^(\e\[([\d;]+)m)*/`
    loop {
        let rest = &bytes[i..];
        if rest.len() >= 2 && rest[0] == 0x1b && rest[1] == b'[' {
            let n = rest[2..]
                .iter()
                .take_while(|b| b.is_ascii_digit() || **b == b';')
                .count();
            if n > 0 && rest.get(2 + n) == Some(&b'm') {
                i += 3 + n;
                continue;
            }
        }
        break;
    }
    let mut out = String::with_capacity(s.len() + 10);
    out.push_str(&s[..i]);
    out.push_str("\x1b[");
    out.push_str(code);
    out.push('m');
    out.push_str(&s[i..]);
    if !out.ends_with("\x1b[0m") {
        out.push_str("\x1b[0m");
    }
    out
}

/// Ruby's `warn(msg)`: the message plus a newline unless it already ends in one.
pub fn warn_line(msg: &str) -> String {
    if msg.ends_with('\n') {
        msg.to_string()
    } else {
        format!("{msg}\n")
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn wraps_once_and_nests_codes() {
        assert_eq!(wrap_with_sgr("x", "31"), "\x1b[31mx\x1b[0m");
        let twice = wrap_with_sgr(&wrap_with_sgr("x\n", "31"), "31");
        assert_eq!(twice, "\x1b[31m\x1b[31mx\n\x1b[0m");
        assert_eq!(paint(false, "x", Sgr::Red), "x");
    }
}
