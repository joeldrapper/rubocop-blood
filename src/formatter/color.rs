//! Terminal colors as the Rainbow gem (3.1.1) writes them.

/// A Rainbow foreground color.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum Color {
    Red,
    Green,
    Yellow,
    Magenta,
    Cyan,
    /// X11 `gray` (190, 190, 190), which Rainbow maps to 256-color 188.
    Gray,
}

impl Color {
    fn codes(self) -> &'static str {
        match self {
            Color::Red => "31",
            Color::Green => "32",
            Color::Yellow => "33",
            Color::Magenta => "35",
            Color::Cyan => "36",
            Color::Gray => "38;5;188",
        }
    }
}

/// A formatter's `rainbow` (`Colorizable#rainbow`): whether it colors.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct Rainbow {
    pub enabled: bool,
}

impl Rainbow {
    /// `Colorizable#rainbow`: `--color` turns it on, `--no-color` or an
    /// output that is not a terminal off, else `Rainbow.enabled`.
    pub fn for_output(color: Option<bool>, tty: bool, global: bool) -> Rainbow {
        let enabled = match color {
            Some(c) => c,
            None => tty && global,
        };
        Rainbow { enabled }
    }

    /// `rainbow.wrap(s).color(c)`.
    pub fn paint(&self, s: &str, color: Color) -> String {
        if self.enabled {
            wrap_with_sgr(s, color.codes())
        } else {
            s.to_string()
        }
    }
}

/// `Rainbow::StringUtils.wrap_with_sgr`: the escape goes after any escapes
/// the string starts with, and the reset is not doubled.
pub fn wrap_with_sgr(s: &str, codes: &str) -> String {
    let bytes = s.as_bytes();
    let mut lead = 0;
    loop {
        let rest = &bytes[lead..];
        if !rest.starts_with(b"\x1b[") {
            break;
        }
        let digits = rest[2..]
            .iter()
            .take_while(|b| b.is_ascii_digit() || **b == b';')
            .count();
        if digits == 0 || rest.get(2 + digits) != Some(&b'm') {
            break;
        }
        lead += 3 + digits;
    }
    let mut out = String::with_capacity(s.len() + 12);
    out.push_str(&s[..lead]);
    out.push_str("\x1b[");
    out.push_str(codes);
    out.push('m');
    out.push_str(&s[lead..]);
    if !out.ends_with("\x1b[0m") {
        out.push_str("\x1b[0m");
    }
    out
}

#[cfg(test)]
mod tests {
    use super::{Color, Rainbow, wrap_with_sgr};

    #[test]
    fn wraps() {
        let r = Rainbow { enabled: true };
        assert_eq!(r.paint("x", Color::Yellow), "\x1b[33mx\x1b[0m");
        assert_eq!(r.paint("x", Color::Gray), "\x1b[38;5;188mx\x1b[0m");
        assert_eq!(
            wrap_with_sgr("\x1b[1mx\x1b[0m", "33"),
            "\x1b[1m\x1b[33mx\x1b[0m"
        );
        assert_eq!(Rainbow { enabled: false }.paint("x", Color::Red), "x");
    }
}
