//! `Style/MixinGrouping`, matched directly on Prism's AST.
//!
//! Upstream (rubocop 1.92.3) runs `on_class`/`on_module` (not `sclass`, not
//! `Class.new do ... end`). It picks `begin_node`, the first `begin` among
//! the node's children (`child_nodes.find(&:begin_type?)`), or the node
//! itself, and checks every `send` child of it that is a `macro?` named
//! `include`/`extend`/`prepend` with arguments. In Prism terms:
//!
//! * The children are the name (never a `begin`), the superclass and the
//!   body. A Parser `begin` is a `ParenthesesNode` (its statements are the
//!   children) or a body `StatementsNode` of two or more statements; a body
//!   of one statement is that statement (a `begin` when it is parenthesized).
//!   So a parenthesized superclass wins over the body: `class A < (B)` checks
//!   the superclass' contents and never the body (quirk, reproduced). With no
//!   `begin`, the children of the class node itself are checked: the
//!   superclass and a single body statement.
//! * A Parser `send` child is a receiverless `CallNode` without a literal
//!   block (a call with one is a `block` node). `macro?` is then always true:
//!   the parent is the class/module, or a `begin` directly in it. Parser's
//!   arguments include a `&blk` block pass.
//! * `separated` (default): a mixin with more than one argument; the
//!   correction replaces the call with one call per argument, last first,
//!   each further line indented by the call's column (`Util#indent`), keeping
//!   parentheses when the call has them.
//! * `grouped`: a mixin whose `sibling_mixins` (the macros of `begin_node` of
//!   that name, argument-less ones included) are more than one. The mixin
//!   that `==` (Parser's structural equality, [`super::util::ParserEq`]) the
//!   first sibling gets all the siblings' arguments, last sibling first;
//!   any other is removed together with the whitespace after the sibling
//!   before the first one it `==` (only when that gap is all whitespace).
//!   Identical mixins therefore all get the grouped call (quirk, reproduced).
//! * Replacement text is the arguments' `source` as Parser's buffer holds it
//!   (UTF-8, CRLF as LF).

use super::util::{
    ParserEq, column, has_parser_args, is_space, literal_block, parser_args, parser_begin_children,
    send_range,
};
use crate::offense::{Edit, Offense, Severity};
use crate::source::SourceFile;
use ruby_prism::{CallNode, ClassNode, ModuleNode, Node};

pub const COP_NAME: &str = "Style/MixinGrouping";

/// This cop's entry ([`super::Cop`]).
pub const COP: super::Cop = super::Cop {
    status: super::Status::Verified,
    native: Some(&MixinGrouping),
    notes: "Verified on 1.92.3: 0 diffs (offenses) on the spec corpus (28) and the 10 corpus variants, plus EnforcedStyle grouped (-c) on the 5 default variants (1885 offenses); 0 diffs with -a and -A on the spec corpus, the 10 corpus variants and grouped on the 5 default variants (603 files corrected); hand-written edge cases (paren superclass, paren body, &blk, splat, numbered param, block-attached mixin, multi-line args, comments, `;`-joined mixins, non-ASCII columns, CRLF) match upstream offenses and -a/-A output for both styles at the default target (Parser) and TargetRubyVersion 3.4 (Prism); quirks reproduced: a parenthesized superclass (`class A < (B)`) hides the body, structurally equal mixins all get the grouped call (so grouped -a never terminates on them: the call doubles each pass, as upstream)",
};

/// The native-cop hook ([`super::NativeCop`]).
pub struct MixinGrouping;

const MIXIN_METHODS: &[&[u8]] = &[b"extend", b"include", b"prepend"];

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
enum Style {
    Separated,
    Grouped,
}

struct Configured {
    style: Style,
}

impl super::NativeCop for MixinGrouping {
    fn name(&self) -> &'static str {
        COP_NAME
    }

    fn configure(
        &self,
        cop_config: &crate::config::CopConfig,
        _config: &crate::config::Config,
    ) -> Result<Box<dyn super::ConfiguredCop>, String> {
        use crate::config::value::Value;
        let style = match cop_config.get("EnforcedStyle").and_then(Value::as_str) {
            Some("separated") => Style::Separated,
            Some("grouped") => Style::Grouped,
            _ => return Err("unsupported EnforcedStyle".into()),
        };
        Ok(Box::new(Configured { style }))
    }

    fn native_autocorrect(&self) -> bool {
        true
    }
}

impl super::ConfiguredCop for Configured {
    fn investigate(&self, file: &super::FileContext<'_>) -> Vec<Offense> {
        use std::os::unix::ffi::OsStrExt;
        let whitequark = file.config.parser_engine() == "parser_whitequark";
        let enc = file.source.encoding();
        let mut c = Checker {
            source: file.source,
            style: self.style,
            eq: ParserEq {
                src: &file.source.raw,
                file_path: Some(file.path.as_os_str().as_bytes()),
                fold_signed_numeric: whitequark,
                stale_heredoc_hash: false,
                legacy_static_regexp: false,
                it_blocks: crate::cops::util::parser_it_blocks(file.config),
                transcoded: !enc.is_binary() && enc.name != "UTF-8",
                numblock: true,
            },
            offenses: vec![],
        };
        let nodes = file.nodes();
        for id in nodes.ids_of_any(&[
            super::nodes::Kind::ClassNode,
            super::nodes::Kind::ModuleNode,
        ]) {
            let n = nodes.node(id);
            if let Some(n) = n.as_class_node() {
                c.visit_class_node(&n);
            } else if let Some(n) = n.as_module_node() {
                c.visit_module_node(&n);
            }
        }
        c.offenses
    }
}

struct Checker<'a> {
    source: &'a SourceFile,
    style: Style,
    eq: ParserEq<'a>,
    offenses: Vec<Offense>,
}

impl Checker<'_> {
    fn visit_class_node(&mut self, node: &ClassNode<'_>) {
        let children = begin_children(node.superclass(), node.body());
        self.on_class(children);
    }

    fn visit_module_node(&mut self, node: &ModuleNode<'_>) {
        let children = begin_children(None, node.body());
        self.on_class(children);
    }
}

/// The children of a Parser `begin` for a `ParenthesesNode`.
fn paren_children<'pr>(body: Option<Node<'pr>>) -> Vec<Node<'pr>> {
    match body {
        None => vec![],
        Some(b) => match b.as_statements_node() {
            Some(s) => s.body().iter().collect(),
            None => vec![b],
        },
    }
}

/// The children of `begin_node` (`child_nodes.find(&:begin_type?) || node`)
/// that can be Parser `send`s: the name never is one.
fn begin_children<'pr>(superclass: Option<Node<'pr>>, body: Option<Node<'pr>>) -> Vec<Node<'pr>> {
    if let Some(p) = superclass.as_ref().and_then(|s| s.as_parentheses_node()) {
        return paren_children(p.body());
    }
    // The body as Parser's child: `None` (nil), one node, or a `begin`.
    let body_single = match body {
        None => None,
        Some(b) => {
            if let Some(children) = parser_begin_children(&b) {
                return children;
            }
            match b.as_statements_node() {
                Some(s) => s.body().iter().next(),
                // `rescue`/`ensure` body: not a `begin`, not a `send`.
                None => Some(b),
            }
        }
    };
    superclass.into_iter().chain(body_single).collect()
}

/// A receiverless Parser `send` among `begin_node`'s children (a `macro?`).
struct Macro<'pr> {
    call: CallNode<'pr>,
    begin: usize,
    end: usize,
    args: Vec<Node<'pr>>,
}

impl<'pr> Macro<'pr> {
    fn name(&self) -> &'pr [u8] {
        self.call.name().as_slice()
    }

    /// `parenthesized?`: `loc.end` is `)`.
    fn parenthesized(&self) -> bool {
        self.call
            .closing_loc()
            .is_some_and(|l| l.as_slice() == b")")
    }
}

fn message(name: &[u8], suffix: &str) -> String {
    format!(
        "Put `{}` mixins in {suffix}.",
        String::from_utf8_lossy(name)
    )
}

impl Checker<'_> {
    fn on_class(&mut self, children: Vec<Node<'_>>) {
        let macros: Vec<Macro<'_>> = children
            .iter()
            .filter_map(|c| c.as_call_node())
            .filter(|c| c.receiver().is_none() && literal_block(c).is_none())
            .map(|call| {
                let (begin, end) = send_range(&call);
                let args = parser_args(call.arguments(), call.block());
                Macro {
                    call,
                    begin,
                    end,
                    args,
                }
            })
            .collect();
        for (i, m) in macros.iter().enumerate() {
            if !MIXIN_METHODS.contains(&m.name()) || !has_parser_args(&m.call) {
                continue;
            }
            match self.style {
                Style::Separated => self.check_separated_style(m),
                Style::Grouped => self.check_grouped_style(&macros, i),
            }
        }
    }

    /// `node.source` as Parser's buffer holds it.
    fn buffer(&self, node: &Node<'_>) -> Vec<u8> {
        let l = node.location();
        let mut out = vec![];
        self.source
            .buffer_bytes(l.start() as usize, l.end() as usize, &mut out);
        out
    }

    fn check_separated_style(&mut self, m: &Macro<'_>) {
        if m.args.len() == 1 {
            return;
        }
        // `separate_mixins`.
        let indent = " ".repeat(column(self.source, m.begin));
        let mut replacement = vec![];
        for (k, arg) in m.args.iter().rev().enumerate() {
            if k > 0 {
                replacement.push(b'\n');
                replacement.extend_from_slice(indent.as_bytes());
            }
            let src = self.buffer(arg);
            mixin_call(&mut replacement, m.name(), &src, m.parenthesized());
        }
        self.add(m, "separate statements", m.begin, m.end, replacement);
    }

    fn check_grouped_style(&mut self, macros: &[Macro<'_>], i: usize) {
        let m = &macros[i];
        let mixins: Vec<&Macro<'_>> = macros.iter().filter(|s| s.name() == m.name()).collect();
        if mixins.len() == 1 {
            return;
        }
        let key = self.eq.sexp(&m.call.as_node());
        let keys: Vec<Vec<u8>> = mixins
            .iter()
            .map(|s| self.eq.sexp(&s.call.as_node()))
            .collect();
        if keys[0] == key {
            // `group_mixins`.
            let mut names = vec![];
            for (k, arg) in mixins.iter().rev().flat_map(|s| s.args.iter()).enumerate() {
                if k > 0 {
                    names.extend_from_slice(b", ");
                }
                names.extend(self.buffer(arg));
            }
            let parenthesized = mixins.iter().any(|s| s.parenthesized());
            let mut replacement = vec![];
            mixin_call(&mut replacement, m.name(), &names, parenthesized);
            self.add(m, "a single statement", m.begin, m.end, replacement);
        } else {
            // `range_to_remove_for_subsequent_mixin`: the sibling before the
            // first one `==` this mixin (never the first: that branch is
            // above).
            let at = keys.iter().position(|k| *k == key).unwrap_or(0);
            let prev = mixins[at.max(1) - 1];
            let (mut begin, mut end) = (m.begin, m.end);
            let (gap_begin, gap_end) = (prev.end.min(m.begin), prev.end.max(m.begin));
            if self.source.raw[gap_begin..gap_end]
                .iter()
                .all(|&b| is_space(b))
            {
                begin = begin.min(gap_begin);
                end = end.max(gap_end);
            }
            self.add(m, "a single statement", begin, end, vec![]);
        }
    }

    /// Adds the offense at the mixin with a replacement of `begin..end`.
    fn add(&mut self, m: &Macro<'_>, suffix: &str, begin: usize, end: usize, repl: Vec<u8>) {
        self.offenses.push(Offense {
            cop_name: COP_NAME.to_string(),
            severity: Severity::Convention,
            message: message(m.name(), suffix),
            begin: m.begin,
            end: m.end,
            correctable: true,
            edits: vec![Edit {
                begin,
                end,
                replacement: repl,
                replacement_json: None,
            }],
            ..Default::default()
        });
    }
}

/// `mixin_call`.
fn mixin_call(out: &mut Vec<u8>, name: &[u8], args: &[u8], parenthesized: bool) {
    out.extend_from_slice(name);
    if parenthesized {
        out.push(b'(');
        out.extend_from_slice(args);
        out.push(b')');
    } else {
        out.push(b' ');
        out.extend_from_slice(args);
    }
}
