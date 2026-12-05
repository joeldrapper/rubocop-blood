//! `Style/IpAddresses`, matched on Prism's AST.
//!
//! Upstream (`StringHelp#on_str`) looks at every Parser `str` with a
//! `loc.begin` (so not heredocs, `%w` elements or the parts of a `dstr`),
//! unless it lies within the range of a regexp seen before
//! (`on_regexp` ignores the node; `part_of_ignored_node?` compares ranges,
//! so the strings of a heredoc body opened inside a regexp's interpolation
//! are not ignored). In Prism those are the `StringNode`s with an opening
//! that is not `<<`.
//!
//! `offense?` takes `node.source[1...-1]`, rejects it when empty, when its
//! downcase is in `AllowedAddresses` (downcased), when longer than 45
//! characters or not starting with a hex digit or `:`, and otherwise matches
//! it against `Resolv::IPv4::Regex` and `Resolv::IPv6::Regex`. Both are
//! anchored and ASCII-only, so contents with any non-ASCII byte are never an
//! offense (whatever the path through `offense?`), and the rest can be
//! checked on bytes.

use crate::config::Value;
use crate::config::regex::Lazy;
use crate::offense::{Offense, Severity};
use crate::source::SourceFile;
use ruby_prism::{
    InterpolatedMatchLastLineNode, InterpolatedRegularExpressionNode, Node, StringNode, Visit,
};

pub const COP_NAME: &str = "Style/IpAddresses";

const MSG: &str = "Do not hardcode IP addresses.";

/// `IPV6_MAX_SIZE`: IPv4-mapped IPv6 is the longest.
const IPV6_MAX_SIZE: usize = 45;

/// `Resolv::IPv4::Regex` (Ruby 3.3.6), its `x` whitespace removed.
static IPV4: Lazy = Lazy::new(concat!(
    r"\A((?x-mi:0|1(?:[0-9][0-9]?)?|2(?:[0-4][0-9]?|5[0-5]?|[6-9])?|[3-9][0-9]?))",
    r"\.((?x-mi:0|1(?:[0-9][0-9]?)?|2(?:[0-4][0-9]?|5[0-5]?|[6-9])?|[3-9][0-9]?))",
    r"\.((?x-mi:0|1(?:[0-9][0-9]?)?|2(?:[0-4][0-9]?|5[0-5]?|[6-9])?|[3-9][0-9]?))",
    r"\.((?x-mi:0|1(?:[0-9][0-9]?)?|2(?:[0-4][0-9]?|5[0-5]?|[6-9])?|[3-9][0-9]?))\z",
));

/// `Resolv::IPv6::Regex` (Ruby 3.3.6), its `x` whitespace removed.
static IPV6: Lazy = Lazy::new(concat!(
    r"(?:(?x-mi:\A(?:[0-9A-Fa-f]{1,4}:){7}[0-9A-Fa-f]{1,4}\z))",
    r"|(?:(?x-mi:\A((?:[0-9A-Fa-f]{1,4}(?::[0-9A-Fa-f]{1,4})*)?)::",
    r"((?:[0-9A-Fa-f]{1,4}(?::[0-9A-Fa-f]{1,4})*)?)\z))",
    r"|(?:(?x-mi:\A((?:[0-9A-Fa-f]{1,4}:){6,6})(\d+)\.(\d+)\.(\d+)\.(\d+)\z))",
    r"|(?:(?x-mi:\A((?:[0-9A-Fa-f]{1,4}(?::[0-9A-Fa-f]{1,4})*)?)::",
    r"((?:[0-9A-Fa-f]{1,4}:)*)(\d+)\.(\d+)\.(\d+)\.(\d+)\z))",
    r"|(?:(?x-mi:\A[Ff][Ee]80(?::[0-9A-Fa-f]{1,4}){7}%[-0-9A-Za-z._~]+\z))",
    r"|(?:(?x-mi:\A[Ff][Ee]80:(?:((?:[0-9A-Fa-f]{1,4}(?::[0-9A-Fa-f]{1,4})*)?)::",
    r"((?:[0-9A-Fa-f]{1,4}(?::[0-9A-Fa-f]{1,4})*)?)",
    r"|:((?:[0-9A-Fa-f]{1,4}(?::[0-9A-Fa-f]{1,4})*)?))?",
    r":[0-9A-Fa-f]{1,4}%[-0-9A-Za-z._~]+\z))",
));

/// This cop's entry ([`super::Cop`]).
pub const COP: super::Cop = super::Cop {
    status: super::Status::Verified,
    native: Some(&IpAddresses),
    notes: "zero diffs: spec corpus, spec suite, repos; AllowedAddresses covered; no autocorrect upstream",
};

pub struct IpAddresses;

struct Configured {
    /// `allowed_addresses`: the entries downcased. Symbols never equal a
    /// string, so only string entries are kept.
    allowed: Vec<String>,
}

impl super::NativeCop for IpAddresses {
    fn name(&self) -> &'static str {
        COP_NAME
    }

    fn configure(
        &self,
        cop_config: &crate::config::CopConfig,
        _config: &crate::config::Config,
    ) -> Result<Box<dyn super::ConfiguredCop>, String> {
        // `Array(cop_config['AllowedAddresses']).map(&:downcase)`: anything
        // but strings and symbols raises, which the bridge reproduces.
        let values = match cop_config.get("AllowedAddresses") {
            None | Some(Value::Nil) => vec![],
            Some(Value::Array(a)) => (**a).clone(),
            Some(v @ (Value::Str(_) | Value::Sym(_))) => vec![v.clone()],
            Some(_) => return Err("AllowedAddresses is not an array of strings".into()),
        };
        let mut allowed = vec![];
        for v in values {
            match v {
                Value::Str(s) => allowed.push(s.to_lowercase()),
                Value::Sym(_) => {}
                _ => return Err("AllowedAddresses entry is not a string".into()),
            }
        }
        Ok(Box::new(Configured { allowed }))
    }
}

impl super::ConfiguredCop for Configured {
    fn investigate(&self, file: &super::FileContext<'_>) -> Vec<Offense> {
        check(file.source, &file.parse.node(), &self.allowed)
    }
}

pub fn check(source: &SourceFile, root: &Node<'_>, allowed: &[String]) -> Vec<Offense> {
    let mut v = Checker {
        source,
        allowed,
        ignored: vec![],
        offenses: vec![],
    };
    v.visit(root);
    v.offenses
}

struct Checker<'a> {
    source: &'a SourceFile,
    allowed: &'a [String],
    /// Ranges of the regexps visited so far (`ignore_node`).
    ignored: Vec<(usize, usize)>,
    offenses: Vec<Offense>,
}

impl Checker<'_> {
    fn on_string(&mut self, node: &StringNode<'_>) {
        let Some(opening) = node.opening_loc() else {
            return;
        };
        if opening.as_slice().starts_with(b"<<") {
            return;
        }
        let loc = node.location();
        let (begin, end) = (loc.start() as usize, loc.end() as usize);
        if self.ignored.iter().any(|&(b, e)| b <= begin && e >= end) {
            return;
        }
        if self.offense(begin, end) {
            self.offenses.push(Offense {
                cop_name: COP_NAME.to_string(),
                severity: Severity::Convention,
                message: MSG.to_string(),
                begin,
                end,
                ..Default::default()
            });
        }
    }

    fn offense(&self, begin: usize, end: usize) -> bool {
        let raw = &self.source.raw[begin..end];
        // `node.source[1...-1]`: the opening is one ASCII character; the
        // last character may not be, but then the slice is non-ASCII.
        if raw.len() < 2 {
            return false;
        }
        let contents = &raw[1..raw.len() - 1];
        if contents.is_empty() || !contents.is_ascii() || !raw[raw.len() - 1].is_ascii() {
            return false;
        }
        let Ok(contents) = std::str::from_utf8(contents) else {
            return false;
        };
        let lower = contents.to_ascii_lowercase();
        if self.allowed.contains(&lower) {
            return false;
        }
        if contents.len() > IPV6_MAX_SIZE {
            return false;
        }
        let first = contents.as_bytes()[0];
        if !(first.is_ascii_digit()
            || first == b':'
            || (b'A'..=b'F').contains(&first)
            || (b'a'..=b'f').contains(&first))
        {
            return false;
        }
        IPV4.is_match(contents) || IPV6.is_match(contents)
    }

    fn ignore(&mut self, node: &Node<'_>) {
        let loc = node.location();
        self.ignored
            .push((loc.start() as usize, loc.end() as usize));
    }
}

impl<'pr> Visit<'pr> for Checker<'_> {
    fn visit_string_node(&mut self, node: &StringNode<'pr>) {
        self.on_string(node);
    }

    fn visit_interpolated_regular_expression_node(
        &mut self,
        node: &InterpolatedRegularExpressionNode<'pr>,
    ) {
        self.ignore(&node.as_node());
        ruby_prism::visit_interpolated_regular_expression_node(self, node);
    }

    fn visit_interpolated_match_last_line_node(
        &mut self,
        node: &InterpolatedMatchLastLineNode<'pr>,
    ) {
        self.ignore(&node.as_node());
        ruby_prism::visit_interpolated_match_last_line_node(self, node);
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use std::path::PathBuf;

    fn run(src: &str, allowed: &[&str]) -> Vec<String> {
        let file = SourceFile::from_bytes(PathBuf::from("t.rb"), src.as_bytes().to_vec());
        let result = ruby_prism::parse(src.as_bytes());
        assert!(result.errors().next().is_none(), "syntax error in {src:?}");
        let allowed: Vec<String> = allowed.iter().map(|s| s.to_lowercase()).collect();
        let mut offs = check(&file, &result.node(), &allowed);
        crate::offense::sort(&mut offs);
        offs.into_iter()
            .map(|o| src[o.begin..o.end].to_string())
            .collect()
    }

    #[test]
    fn addresses() {
        for s in [
            "'255.255.255.255'",
            "'2001:0db8:85a3:0000:0000:8a2e:0370:7334'",
            "'2001:db8::1'",
            "'1::'",
            "'::1'",
            "'fe80::1%eth0'",
            "'::ffff:192.168.0.1'",
            "%q(1.2.3.4)",
        ] {
            let want: Vec<String> = if s.starts_with('%') {
                vec![]
            } else {
                vec![s.to_string()]
            };
            assert_eq!(run(s, &["::"]), want, "{s}");
        }
        for s in [
            "''",
            "'::'",
            "'578.194.591.059'",
            "'My IP is 192.168.1.1'",
            "'2001:db8::1xyz'",
            "?1",
            "'1.2.3.4é'",
        ] {
            assert!(run(s, &["::"]).is_empty(), "{s}");
        }
        assert_eq!(run("'::'", &[]), vec!["'::'"]);
        assert!(run("'A::B'", &["a::b"]).is_empty());
    }

    #[test]
    fn contexts() {
        assert_eq!(run("x = \"#{'1.2.3.4'}\"", &[]), vec!["'1.2.3.4'"]);
        assert_eq!(run("x = '1.2.3.4' 'b'", &[]), vec!["'1.2.3.4'"]);
        assert!(run("x = %w[1.2.3.4]", &[]).is_empty());
        assert!(run("x = <<~A\n  1.2.3.4\nA\n", &[]).is_empty());
        assert!(run("x = /#{'1.2.3.4'}/", &[]).is_empty());
        assert_eq!(
            run("x = /#{<<~A}/\n#{'1.2.3.4'}\nA\n", &[]),
            vec!["'1.2.3.4'"]
        );
    }
}
