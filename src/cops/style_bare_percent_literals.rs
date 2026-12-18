//! `Style/BarePercentLiterals`, matched on Prism's AST.
//!
//! Upstream checks the `loc.begin` of every Parser `str`/`dstr` that is not a
//! heredoc. Which Parser node owns a `loc.begin` maps directly onto Prism:
//! a `StringNode` or `InterpolatedStringNode` with an `opening_loc` (a
//! multi-line literal that Parser splits into a `dstr` with `str` children
//! keeps the delimiter on the `dstr`, as Prism does; `%w`/`%W` elements and
//! the parts of an interpolated literal have none, and adjacent-literal
//! concatenations have one per piece in both). Heredoc openings start with
//! `<<`, `?a` with `?`, quotes with a quote, so only `%`-openings matter.

use crate::offense::{Edit, Offense, Severity};
use ruby_prism::{InterpolatedStringNode, Location, StringNode};

pub const COP_NAME: &str = "Style/BarePercentLiterals";

/// This cop's entry ([`super::Cop`]).
pub const COP: super::Cop = super::Cop {
    status: super::Status::Verified,
    native: Some(&BarePercentLiterals),
    notes: "zero diffs, EnforcedStyle bare_percent and percent_q: spec corpus, 5 repos (src + default), edge cases (%/%Q/%q with every delimiter, interpolation, nesting, multiline, continuations, heredocs, CRLF, ISO-8859-1, disable comments, csend/numblock/itblock); -a/-A output identical under both styles",
};

pub struct BarePercentLiterals;

#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum Style {
    BarePercent,
    PercentQ,
}

struct Configured {
    style: Style,
}

impl super::NativeCop for BarePercentLiterals {
    fn name(&self) -> &'static str {
        COP_NAME
    }

    fn configure(
        &self,
        cop_config: &crate::config::CopConfig,
        _config: &crate::config::Config,
    ) -> Result<Box<dyn super::ConfiguredCop>, String> {
        let style = match cop_config.get("EnforcedStyle") {
            None => Style::BarePercent,
            Some(v) => match v.as_str() {
                Some("bare_percent") => Style::BarePercent,
                Some("percent_q") => Style::PercentQ,
                _ => return Err(format!("unsupported EnforcedStyle {}", v.to_s())),
            },
        };
        Ok(Box::new(Configured { style }))
    }

    fn native_autocorrect(&self) -> bool {
        true
    }
}

impl super::ConfiguredCop for Configured {
    fn investigate(&self, file: &super::FileContext<'_>) -> Vec<Offense> {
        check(&file.source.raw, file.nodes(), self.style)
    }
}

pub fn check(src: &[u8], nodes: &super::nodes::NodeIndex<'_>, style: Style) -> Vec<Offense> {
    let mut v = Checker {
        src,
        style,
        offenses: vec![],
    };
    for id in nodes.ids_of_any(&[
        super::nodes::Kind::StringNode,
        super::nodes::Kind::InterpolatedStringNode,
    ]) {
        let n = nodes.node(id);
        if let Some(n) = n.as_string_node() {
            v.visit_string_node(&n);
        } else if let Some(n) = n.as_interpolated_string_node() {
            v.visit_interpolated_string_node(&n);
        }
    }
    v.offenses
}

struct Checker<'a> {
    src: &'a [u8],
    style: Style,
    offenses: Vec<Offense>,
}

impl Checker<'_> {
    fn on_opening(&mut self, opening: Option<Location<'_>>) {
        let Some(opening) = opening else { return };
        let (begin, end) = (opening.start() as usize, opening.end() as usize);
        let source = &self.src[begin..end];
        // `requires_percent_q?`: `/^%[^\w]/` (ASCII `\w`);
        // `requires_bare_percent?`: `start_with?('%Q')`.
        let (good, bad, replacement): (&str, &str, &[u8]) = match self.style {
            Style::PercentQ
                if source.len() >= 2
                    && source[0] == b'%'
                    && !(source[1].is_ascii_alphanumeric() || source[1] == b'_') =>
            {
                ("Q", "", b"%Q")
            }
            Style::BarePercent if source.starts_with(b"%Q") => ("", "Q", b"%"),
            _ => return,
        };
        // `source.sub(/%Q?/, replacement)`: the leading `%` or `%Q`.
        let prefix = if source.starts_with(b"%Q") { 2 } else { 1 };
        let mut new = replacement.to_vec();
        new.extend_from_slice(&source[prefix..]);
        self.offenses.push(Offense {
            cop_name: COP_NAME.to_string(),
            severity: Severity::Convention,
            message: format!("Use `%{good}` instead of `%{bad}`."),
            begin,
            end,
            correctable: true,
            edits: vec![Edit {
                begin,
                end,
                replacement: new,
                replacement_json: None,
            }],
            ..Default::default()
        });
    }
}

impl Checker<'_> {
    fn visit_string_node(&mut self, node: &StringNode<'_>) {
        self.on_opening(node.opening_loc());
    }

    fn visit_interpolated_string_node(&mut self, node: &InterpolatedStringNode<'_>) {
        self.on_opening(node.opening_loc());
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    fn run(src: &str, style: Style) -> Vec<(String, String, String)> {
        let result = ruby_prism::parse(src.as_bytes());
        assert!(result.errors().next().is_none(), "syntax error in {src:?}");
        check(
            src.as_bytes(),
            &crate::cops::nodes::NodeIndex::build(&result.node()),
            style,
        )
        .into_iter()
        .map(|o| {
            (
                src[o.begin..o.end].to_string(),
                o.message,
                String::from_utf8(o.edits[0].replacement.clone()).unwrap(),
            )
        })
        .collect()
    }

    fn found(src: &str, style: Style) -> Vec<String> {
        run(src, style).into_iter().map(|(s, _, _)| s).collect()
    }

    #[test]
    fn bare_percent() {
        let s = Style::BarePercent;
        assert_eq!(
            run("%Q(x)", s),
            vec![("%Q(".into(), "Use `%` instead of `%Q`.".into(), "%(".into())]
        );
        assert_eq!(found("%Q(x\ny)", s), vec!["%Q("]);
        assert_eq!(found("%Q(a\n#{1} b)", s), vec!["%Q("]);
        assert_eq!(found("%W(#{%Q(z)} q)", s), vec!["%Q("]);
        assert_eq!(found("\"#{%Q(i)}\"", s), vec!["%Q("]);
        assert_eq!(found("<<~X\n  #{%Q(h)}\nX\n", s), vec!["%Q("]);
        assert_eq!(found("x = %Q(a) \\\n  \"b\"", s), vec!["%Q("]);
        assert!(found("%(x); %q(x); 'a'; \"b\"; ?a; <<~X\nX\n", s).is_empty());
    }

    #[test]
    fn percent_q() {
        let s = Style::PercentQ;
        assert_eq!(
            run("%|x|", s),
            vec![("%|".into(), "Use `%Q` instead of `%`.".into(), "%Q|".into())]
        );
        assert_eq!(found("%(a#{1})", s), vec!["%("]);
        assert!(found("%Q(x); %q(x); %w(a); %i(a); 'a'", s).is_empty());
    }
}
