//! `Style/MethodDefParentheses`, matched directly on Prism's AST.
//!
//! Upstream (rubocop 1.92.3) looks at every `def`/`defs` node's `args`
//! child. Parser-vs-Prism mapping:
//!
//! * `def`/`defs` are both a `DefNode`; `loc.name` is `name_loc`, and
//!   `endless?` (no `loc.end`) is an `equal_loc`.
//! * The `args` node's `loc.begin`/`loc.end` are the `DefNode`'s
//!   `lparen_loc`/`rparen_loc`, so `parentheses?(args)` (`loc.end` is `)`)
//!   is `rparen_loc` being present. Its expression is `(`..`)` with
//!   parentheses, else the span of the first to the last parameter, else
//!   none (`line_count` 0, so never `multiline?`).
//! * Parser's argument list is Prism's `requireds`, `optionals`, `rest`,
//!   `posts`, `keywords`, `keyword_rest`, `block`, in source order. A
//!   `ForwardingParameterNode` (`keyword_rest`) is `forward_arg`; a nameless
//!   `RestParameterNode`, `KeywordRestParameterNode` or `BlockParameterNode`
//!   is an anonymous `restarg`, `kwrestarg` or `blockarg`; a
//!   `MultiTargetNode` among the requireds is `mlhs` (only a required can be
//!   the first parameter and be one).
//!
//! The `unwanted_parentheses` correction only replaces (`edits`);
//! `missing_parentheses` inserts after the arguments, so it is a corrector.
//! `ConfigurableEnforcedStyle`'s style detection only feeds
//! `--auto-gen-config` and is not reproduced here.

use crate::offense::{Edit, Offense, Severity};
use ruby_prism::{DefNode, Node, Visit};

pub const COP_NAME: &str = "Style/MethodDefParentheses";

const MSG_PRESENT: &str = "Use def without parentheses.";
const MSG_MISSING: &str = "Use def with parentheses when there are parameters.";

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum EnforcedStyle {
    Parens,
    NoParens,
    NoParensExceptMultiline,
}

#[derive(Debug, Clone)]
pub struct Config {
    pub style: EnforcedStyle,
}

pub const COP: super::Cop = super::Cop {
    status: super::Status::Verified,
    native: Some(&MethodDefParentheses),
    notes: "zero diffs: spec corpus, 5 repos (src + default), all three EnforcedStyle values; autocorrect -a/-A on rails/mastodon/discourse (every style) and the spec corpus",
};

/// The native-cop hook ([`super::NativeCop`]).
pub struct MethodDefParentheses;

impl super::NativeCop for MethodDefParentheses {
    fn name(&self) -> &'static str {
        COP_NAME
    }

    fn native_autocorrect(&self) -> bool {
        true
    }

    fn configure(
        &self,
        cop_config: &crate::config::CopConfig,
        _config: &crate::config::Config,
    ) -> Result<Box<dyn super::ConfiguredCop>, String> {
        let name = cop_config
            .str("EnforcedStyle")
            .ok_or("EnforcedStyle is not a string")?;
        let style = match name {
            "require_parentheses" => EnforcedStyle::Parens,
            "require_no_parentheses" => EnforcedStyle::NoParens,
            "require_no_parentheses_except_multiline" => EnforcedStyle::NoParensExceptMultiline,
            other => return Err(format!("unknown EnforcedStyle {other}")),
        };
        // `ConfigurableEnforcedStyle#style` raises unless the style is one
        // of `SupportedStyles`.
        if cop_config.get("SupportedStyles").is_some()
            && !cop_config
                .strings("SupportedStyles")
                .iter()
                .any(|s| s == name)
        {
            return Err(format!("EnforcedStyle {name} is not a supported style"));
        }
        Ok(Box::new(Config { style }))
    }
}

impl super::ConfiguredCop for Config {
    fn investigate(&self, file: &super::FileContext<'_>) -> Vec<Offense> {
        let mut v = Checker {
            cfg: self,
            src: file.source,
            offenses: vec![],
        };
        v.visit(&file.parse.node());
        v.offenses
    }
}

struct Checker<'a> {
    cfg: &'a Config,
    src: &'a crate::source::SourceFile,
    offenses: Vec<Offense>,
}

impl<'pr> Visit<'pr> for Checker<'_> {
    fn visit_def_node(&mut self, node: &DefNode<'pr>) {
        self.on_def(node);
        ruby_prism::visit_def_node(self, node);
    }
}

/// Parser's `args` children, in order.
fn arguments<'pr>(node: &DefNode<'pr>) -> Vec<Node<'pr>> {
    let mut out = vec![];
    if let Some(p) = node.parameters() {
        out.extend(p.requireds().iter());
        out.extend(p.optionals().iter());
        out.extend(p.rest());
        out.extend(p.posts().iter());
        out.extend(p.keywords().iter());
        out.extend(p.keyword_rest());
        out.extend(p.block());
    }
    out
}

fn start(n: &Node<'_>) -> usize {
    n.location().start() as usize
}

fn end(n: &Node<'_>) -> usize {
    n.location().end() as usize
}

impl Checker<'_> {
    fn line(&self, byte: usize) -> usize {
        super::util::line0(self.src, byte)
    }

    fn on_def(&mut self, node: &DefNode<'_>) {
        let args = arguments(node);
        let parens = match (node.lparen_loc(), node.rparen_loc()) {
            (Some(l), Some(r)) => Some((l.start() as usize, r.start() as usize)),
            _ => None,
        };
        // `args.source_range`.
        let range = match (parens, args.first(), args.last()) {
            (Some((l, r)), _, _) => Some((l, r + 1)),
            (None, Some(f), Some(la)) => Some((start(f), end(la))),
            _ => None,
        };

        if self.require_parentheses(range) {
            if !args.is_empty() && parens.is_none() {
                self.missing_parentheses(node, range.unwrap());
            }
        } else if self.forced_parentheses(node, &args, parens) {
            // correct style
        } else if let Some((l, r)) = parens {
            self.unwanted_parentheses(l, r);
        }
    }

    fn require_parentheses(&self, range: Option<(usize, usize)>) -> bool {
        match self.cfg.style {
            EnforcedStyle::Parens => true,
            EnforcedStyle::NoParens => false,
            EnforcedStyle::NoParensExceptMultiline => {
                range.is_some_and(|(b, e)| self.line(b) != self.line(e))
            }
        }
    }

    fn missing_parentheses(&mut self, node: &DefNode<'_>, (b, e): (usize, usize)) {
        // `range_before_arguments`: from the end of the name to the first
        // argument, cut before its last line break.
        let name_end = node.name_loc().end() as usize;
        let gap = &self.src.raw[name_end..b];
        let gap_end = match gap.iter().rposition(|&c| c == b'\n') {
            // Parser's buffer has no `\r` before the `\n`; leaving it in
            // place keeps the line ending as the raw source has it.
            Some(i) if i > 0 && gap[i - 1] == b'\r' => name_end + i - 1,
            Some(i) => name_end + i,
            None => b,
        };
        let mut c = crate::corrector::Corrector::new(self.src.raw.len());
        let ok = c.replace(name_end, gap_end, "(").is_ok() && c.insert_after(b, e, ")").is_ok();
        let mut o = super::util::offense(
            COP_NAME,
            Severity::Convention,
            MSG_MISSING.to_string(),
            b,
            e,
            None,
        );
        o.correctable = true;
        if ok {
            o.corrector = Some(c);
        }
        self.offenses.push(o);
    }

    fn forced_parentheses(
        &self,
        node: &DefNode<'_>,
        args: &[Node<'_>],
        parens: Option<(usize, usize)>,
    ) -> bool {
        node.equal_loc().is_some()
            || anonymous_arguments(args)
            || self.arguments_on_own_line(args, parens)
            || args
                .first()
                .is_some_and(|a| a.as_multi_target_node().is_some())
    }

    fn arguments_on_own_line(&self, args: &[Node<'_>], parens: Option<(usize, usize)>) -> bool {
        match (args.first(), parens) {
            (Some(first), Some((l, _))) => self.line(l) != self.line(start(first)),
            _ => false,
        }
    }

    fn unwanted_parentheses(&mut self, l: usize, r: usize) {
        let mut edits = vec![edit(l, l + 1, b" ")];
        if self.code_after_arguments(r) {
            edits.push(edit(r, r + 1, b";"));
        } else {
            edits.push(edit(r, r + 1, b""));
        }
        self.offenses.push(super::util::offense(
            COP_NAME,
            Severity::Convention,
            MSG_PRESENT.to_string(),
            l,
            r + 1,
            Some(edits),
        ));
    }

    /// `code_after_arguments?`: the rest of the closing parenthesis's line,
    /// stripped as `String#strip` does, is neither empty nor a `;` or `#`.
    fn code_after_arguments(&self, r: usize) -> bool {
        let raw = &self.src.raw;
        let line_end = raw[r + 1..]
            .iter()
            .position(|&c| c == b'\n')
            .map_or(raw.len(), |i| r + 1 + i);
        let rest = &raw[r + 1..line_end];
        let ws = |c: &u8| matches!(c, b' ' | b'\t' | b'\n' | b'\x0b' | b'\x0c' | b'\r' | b'\0');
        match rest.iter().find(|c| !ws(c)) {
            None => false,
            Some(&c) => c != b';' && c != b'#',
        }
    }
}

/// `anonymous_arguments?`: a `forward_arg`, a nameless `restarg` or
/// `kwrestarg`, or a nameless `blockarg` as the last argument.
fn anonymous_arguments(args: &[Node<'_>]) -> bool {
    let anon = args.iter().any(|a| {
        a.as_forwarding_parameter_node().is_some()
            || a.as_rest_parameter_node()
                .is_some_and(|r| r.name().is_none())
            || a.as_keyword_rest_parameter_node()
                .is_some_and(|r| r.name().is_none())
    });
    anon || args.last().is_some_and(|a| {
        a.as_block_parameter_node()
            .is_some_and(|b| b.name().is_none())
    })
}

fn edit(begin: usize, end: usize, replacement: &[u8]) -> Edit {
    Edit {
        begin,
        end,
        replacement: replacement.to_vec(),
        replacement_json: None,
    }
}
