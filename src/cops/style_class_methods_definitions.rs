//! `Style/ClassMethodsDefinitions`, on Prism's AST.
//!
//! Upstream (rubocop 1.92.3) has two callbacks, one per `EnforcedStyle`:
//!
//! * `self_class`: `on_defs` reports every `def self.x` (`(defs (self) ...)`)
//!   without a correction. Parser unwraps the parentheses of a singleton
//!   `def (self).x` (the receiver is `self` itself), Prism keeps a
//!   `ParenthesesNode` around one statement: one such level is unwrapped
//!   here.
//! * `def_self`: `on_sclass` reports a `class << self` (`(sclass (self)
//!   body)`; `class << (self)` is a `begin` in Parser and does not count)
//!   whose `def` children are all public and all on lines of their own.
//!
//! Parser shapes of the `sclass` body (`def_nodes`): `nil` for an empty
//! body; the statement itself for a single statement; a `begin` for two or
//! more statements or a lone parenthesized one (`parser_begin_children`); a
//! `rescue`/`ensure` node when Prism's body is a `BeginNode`. Only a `def`
//! body or the `def` children (a receiver-less `DefNode`) of a `begin` are
//! the cop's defs; `defs` and parenthesized defs inside a `begin` are not.
//!
//! `VisibilityHelp#node_visibility` on such a def: its parent is never a
//! `private def ...` call, so only the siblings matter: the last right
//! sibling `(send nil? {private protected public} <(sym :name) ...>)`
//! (receiver-less `CallNode` without a literal block, any argument a
//! `SymbolNode` with the def's name; a `&blk` is an argument in Parser), else
//! the last left sibling `(send nil? {private protected public})` (no
//! arguments, no block). A sole-statement def has no such siblings.
//!
//! The correction (`autocorrect_sclass`) removes each def with
//! `CommentsHelp#source_range_with_comment`, which starts at the newline
//! before the def's line, or before the line of the first comment
//! `processed_source.ast_with_comments` (Parser's `Comment::Associator`)
//! gives the def when that comment is on an earlier line. The associator
//! hands a def its leading comments: the comments left after every node
//! visited before it, which here is the previous `begin` child or the
//! `sclass` identifier (`self`). After that node, every comment ending
//! within it and every comment on its last line is taken, so the def's first
//! comment is the first comment after that node's last line, if it ends
//! before the def. The associator first skips a leading shebang, magic
//! comment and encoding comment of the file (`advance_through_directives`),
//! which then belong to no node. The range ends at the end of the def's
//! last line. Its text gets `def self.<name>` spliced over `def <name>`, the
//! `sclass`-to-def indentation difference removed from the start of every
//! line (`gsub(/^ {n}/, '')`, a no-op for 0, a literal ` {-n}` for a
//! negative difference) and is `chomp`ed. An `sclass` holding only defs is
//! removed and the first text `strip!`ped; otherwise a newline is inserted
//! after it. The texts, joined with newlines, are inserted after the
//! `sclass`. A `class << self` inside one whose corrector block ran
//! (`ignore_node`, only when the offense's lines are enabled) gets no
//! correction.

use crate::directives::Comment;
use crate::offense::{Offense, Severity};
use crate::source::SourceFile;
use ruby_prism::{DefNode, Node, SingletonClassNode};

pub const COP_NAME: &str = "Style/ClassMethodsDefinitions";

/// This cop's entry ([`super::Cop`]).
pub const COP: super::Cop = super::Cop {
    status: super::Status::Verified,
    native: Some(&ClassMethodsDefinitions),
    notes: "0 diffs on the spec corpus, 5 repos (src + default), difftest -a/-A (rails, mastodon, discourse, rubocop specs) and an ISO-8859-1 fixture at Ruby 2.7 and 3.4; both EnforcedStyles on the default repos and spec corpus; edge-case -a/-A corrections byte-identical in both styles (comments, CRLF, nested sclass, directives)",
};

const MSG_SCLASS: &str = "Do not define public methods within class << self.";
const MSG_DEFS: &str = "Use `class << self` to define a class method.";

/// The native-cop hook ([`super::NativeCop`]).
pub struct ClassMethodsDefinitions;

#[derive(Clone, Copy, PartialEq, Eq)]
enum Style {
    DefSelf,
    SelfClass,
}

struct Configured {
    style: Style,
}

impl super::NativeCop for ClassMethodsDefinitions {
    fn name(&self) -> &'static str {
        COP_NAME
    }

    fn configure(
        &self,
        cop_config: &crate::config::CopConfig,
        _config: &crate::config::Config,
    ) -> Result<Box<dyn super::ConfiguredCop>, String> {
        use crate::config::value::Value;
        // `ConfigurableEnforcedStyle#style`: raises unless the style is one
        // of `SupportedStyles`; leave anything unusual to the bridge.
        let name = cop_config
            .get("EnforcedStyle")
            .and_then(Value::as_str)
            .ok_or("unsupported EnforcedStyle")?;
        let style = match name {
            "def_self" => Style::DefSelf,
            "self_class" => Style::SelfClass,
            _ => return Err("unsupported EnforcedStyle".into()),
        };
        let supported = cop_config
            .get("SupportedStyles")
            .map(Value::to_array)
            .unwrap_or_default();
        if !supported.iter().any(|v| v.as_str() == Some(name)) {
            return Err("EnforcedStyle not in SupportedStyles".into());
        }
        Ok(Box::new(Configured { style }))
    }

    fn native_autocorrect(&self) -> bool {
        true
    }
}

impl super::ConfiguredCop for Configured {
    fn investigate(&self, file: &super::FileContext<'_>) -> Vec<Offense> {
        let mut ck = Checker {
            file,
            src: file.source,
            style: self.style,
            comments: None,
            ignored_depth: 0,
            out: vec![],
        };
        use super::nodes::Kind;
        let nodes = file.nodes();
        // Subtree ends of the enclosing `ignore_node`d `sclass`es.
        let mut ignored: Vec<u32> = vec![];
        for id in nodes.ids_of_any(&[Kind::SingletonClassNode, Kind::DefNode]) {
            while ignored.last().is_some_and(|&end| id >= end) {
                ignored.pop();
            }
            ck.ignored_depth = ignored.len();
            let node = nodes.node(id);
            if let Some(sclass) = node.as_singleton_class_node() {
                if ck.on_sclass(&sclass) {
                    ignored.push(nodes.subtree(id).end);
                }
            } else if let Some(def) = node.as_def_node() {
                ck.on_defs(&def);
            }
        }
        ck.out
    }
}

/// The file's comments the associator can hand out: `(end, line0)` of each,
/// after `advance_through_directives`.
type Comments = Vec<(usize, usize)>;

struct Checker<'a, 'f> {
    file: &'a super::FileContext<'f>,
    src: &'a SourceFile,
    style: Style,
    comments: Option<Comments>,
    /// How many enclosing `sclass`es were `ignore_node`d.
    ignored_depth: usize,
    out: Vec<Offense>,
}

/// One def of `def_nodes`, with the node the associator visits before it.
struct SDef<'pr> {
    def: DefNode<'pr>,
    /// End of the previous `begin` child, or of the `sclass` identifier.
    prev_end: usize,
}

impl<'pr> Checker<'_, '_> {
    fn on_defs(&mut self, node: &DefNode<'pr>) {
        if self.style == Style::DefSelf {
            return;
        }
        let Some(recv) = node.receiver() else {
            return;
        };
        if !is_self_receiver(&recv) {
            return;
        }
        let loc = node.location();
        self.out.push(Offense {
            cop_name: COP_NAME.to_string(),
            severity: Severity::Convention,
            message: MSG_DEFS.to_string(),
            begin: loc.start() as usize,
            end: loc.end() as usize,
            ..Default::default()
        });
    }

    /// `on_sclass`; whether the node was `ignore_node`d.
    fn on_sclass(&mut self, node: &SingletonClassNode<'pr>) -> bool {
        if self.style != Style::DefSelf {
            return false;
        }
        let ident = node.expression();
        if ident.as_self_node().is_none() {
            return false;
        }
        let ident_end = ident.location().end() as usize;
        let Some((defs, only_methods)) = def_nodes(node, ident_end) else {
            return false;
        };
        // `all_methods_public?`: `def_nodes` is not empty and every one is
        // public.
        if defs.is_empty() || !defs.iter().all(|d| d.public) {
            return false;
        }
        if !defs.iter().all(|d| self.on_own_lines(&d.sdef.def)) {
            return false;
        }
        let loc = node.location();
        let (begin, end) = (loc.start() as usize, loc.end() as usize);
        let mut offense = Offense {
            cop_name: COP_NAME.to_string(),
            severity: Severity::Convention,
            message: MSG_SCLASS.to_string(),
            begin,
            end,
            ..Default::default()
        };
        // `add_offense` runs the block only on enabled lines.
        let mut ignored = false;
        if self.file.enabled_lines(COP_NAME, begin, end) && self.ignored_depth == 0 {
            let corrector = self.autocorrect_sclass(begin, end, &defs, only_methods);
            offense.correctable = true;
            offense.corrector = Some(corrector);
            ignored = true;
        }
        self.out.push(offense);
        ignored
    }

    /// `on_own_lines?(def_node.source_range)`.
    fn on_own_lines(&self, def: &DefNode<'_>) -> bool {
        let raw = &self.src.raw;
        let loc = def.location();
        let (b, e) = (loc.start() as usize, loc.end() as usize);
        // `no_code_before?`: `/\A[\s;]*\z/` on the line before the def.
        let start = crate::cops::util::line_start_of(self.src, b);
        if !raw[start..b]
            .iter()
            .all(|&c| crate::cops::util::is_space(c) || c == b';')
        {
            return false;
        }
        // `no_code_after?`: the rest of the last line, stripped, without
        // leading `;+\s*`, is empty or a comment.
        let line_end = crate::cops::util::line_end_of(raw, e);
        let text = self.src.text(e, line_end.max(e));
        let trailing = ruby_strip(&text);
        let trailing = if trailing.starts_with(';') {
            trailing
                .trim_start_matches(';')
                .trim_start_matches(is_space_char)
        } else {
            trailing
        };
        trailing.is_empty() || trailing.starts_with('#')
    }

    fn autocorrect_sclass(
        &mut self,
        begin: usize,
        end: usize,
        defs: &[VDef<'pr>],
        only_methods: bool,
    ) -> crate::corrector::Corrector {
        let mut corrector = crate::corrector::Corrector::new(self.src.raw.len());
        let mut rewritten: Vec<Vec<u8>> = vec![];
        let sclass_col = crate::cops::util::column(self.src, begin) as i64;
        for d in defs {
            if !d.public {
                continue;
            }
            let (rb, re, source) = self.extract_def_from_sclass(&d.sdef, sclass_col);
            let _ = corrector.remove(rb, re);
            rewritten.push(source);
        }
        if only_methods {
            let _ = corrector.remove(begin, end);
            if let Some(first) = rewritten.first_mut() {
                *first = ruby_strip_bytes(first).to_vec();
            }
        } else {
            let _ = corrector.insert_after(begin, end, b"\n".to_vec());
        }
        let _ = corrector.insert_after(begin, end, rewritten.join(&b'\n'));
        corrector
    }

    /// `extract_def_from_sclass`: the removal range and the rewritten text.
    fn extract_def_from_sclass(
        &mut self,
        d: &SDef<'pr>,
        sclass_col: i64,
    ) -> (usize, usize, Vec<u8>) {
        let def = &d.def;
        let loc = def.location();
        let (db, de) = (loc.start() as usize, loc.end() as usize);
        let lines = self.src.line_index();
        let def_line = lines.line_of(db);
        // `begin_pos_with_comment`.
        let mut first_line = def_line;
        if let Some(c_line) = self.first_leading_comment(d.prev_end, db)
            && c_line < def_line
        {
            first_line = c_line;
        }
        let rb = self.start_line_position(first_line);
        let re = crate::cops::util::line_end_of(&self.src.raw, de);
        // `prefix_def_with_self`, on the buffer's bytes (`Range#source`).
        let kw = def.def_keyword_loc().start() as usize;
        let name_loc = def.name_loc();
        let (name_begin, name_end) = (name_loc.start() as usize, name_loc.end() as usize);
        let mut source = Vec::new();
        self.src.buffer_bytes(rb, kw, &mut source);
        source.extend_from_slice(b"def self.");
        self.src.buffer_bytes(name_begin, name_end, &mut source);
        self.src.buffer_bytes(name_end, re, &mut source);
        // `gsub(/^ {n}/, '')`.
        let diff = crate::cops::util::column(self.src, db) as i64 - sclass_col;
        let source = remove_indentation(&source, diff);
        (rb, re, chomp(&source).to_vec())
    }

    /// `start_line_position`: the buffer offset before the line's start (the
    /// newline ending the previous line; the CR of a CRLF in `raw`).
    fn start_line_position(&self, line0: usize) -> usize {
        let raw = &self.src.raw;
        let start = self.src.line_index().line_start(line0);
        let mut p = start.saturating_sub(1);
        if p > 0 && raw[p] == b'\n' && raw[p - 1] == b'\r' {
            p -= 1;
        }
        p
    }

    /// The first comment the associator gives the def at `def_start` as a
    /// leading comment, after the node ending at `prev_end` was visited.
    /// Its 0-based line.
    fn first_leading_comment(&mut self, prev_end: usize, def_start: usize) -> Option<usize> {
        let lines = self.src.line_index();
        let prev_last = lines.line_of(prev_end);
        let comments = self.comments.get_or_insert_with(|| {
            associable_comments(self.src, &crate::directives::comments(self.file.parse))
        });
        let &(c_end, c_line) = comments
            .iter()
            .find(|&&(c_end, c_line)| c_end > prev_end && c_line != prev_last)?;
        (c_end <= def_start).then_some(c_line)
    }
}

/// A def of `def_nodes` with its visibility.
struct VDef<'pr> {
    sdef: SDef<'pr>,
    public: bool,
}

/// `def_nodes(sclass_node)` with `node_visibility == :public` for each, and
/// `sclass_only_has_methods?`. `None` when there are no defs.
fn def_nodes<'pr>(
    node: &SingletonClassNode<'pr>,
    ident_end: usize,
) -> Option<(Vec<VDef<'pr>>, bool)> {
    let body = node.body()?;
    body.as_statements_node()?;
    if let Some(children) = crate::cops::util::parser_begin_children(&body) {
        let mut out = vec![];
        let mut prev_end = ident_end;
        for (i, child) in children.iter().enumerate() {
            if let Some(def) = child.as_def_node()
                && def.receiver().is_none()
            {
                let public = visibility_public(&def, &children[..i], &children[i + 1..]);
                out.push(VDef {
                    sdef: SDef { def, prev_end },
                    public,
                });
            }
            prev_end = child.location().end() as usize;
        }
        let only = children
            .iter()
            .all(|c| c.as_def_node().is_some_and(|d| d.receiver().is_none()));
        return Some((out, only));
    }
    let stmt = body.as_statements_node()?.body().iter().next()?;
    let def = stmt.as_def_node()?;
    if def.receiver().is_some() {
        return None;
    }
    Some((
        vec![VDef {
            sdef: SDef {
                def,
                prev_end: ident_end,
            },
            public: true,
        }],
        true,
    ))
}

const VISIBILITY_SCOPES: [&[u8]; 3] = [b"private", b"protected", b"public"];

/// `node_visibility(def) == :public` for a def among `begin` children.
fn visibility_public(def: &DefNode<'_>, left: &[Node<'_>], right: &[Node<'_>]) -> bool {
    let name = def.name();
    let name = name.as_slice();
    // `node_visibility_from_visibility_inline_on_method_name`.
    for sib in right.iter().rev() {
        if let Some(call) = visibility_send(sib) {
            let names_it = call.arguments().is_some_and(|args| {
                args.arguments()
                    .iter()
                    .any(|a| a.as_symbol_node().is_some_and(|s| s.unescaped() == name))
            });
            if names_it {
                return call.name().as_slice() == b"public";
            }
        }
    }
    // `node_visibility_from_visibility_block`.
    for sib in left.iter().rev() {
        if let Some(call) = visibility_send(sib)
            && !crate::cops::util::has_parser_args(&call)
        {
            return call.name().as_slice() == b"public";
        }
    }
    true
}

/// `(send nil? VISIBILITY_SCOPES ...)`: a receiver-less call of one of the
/// visibility methods, without a literal block.
fn visibility_send<'pr>(node: &Node<'pr>) -> Option<ruby_prism::CallNode<'pr>> {
    let call = node.as_call_node()?;
    if call.receiver().is_some()
        || crate::cops::util::literal_block(&call).is_some()
        || !VISIBILITY_SCOPES.contains(&call.name().as_slice())
    {
        return None;
    }
    Some(call)
}

/// `node.receiver.self_type?` on a `defs`; Parser drops the parentheses of
/// `def (self).x`.
fn is_self_receiver(recv: &Node<'_>) -> bool {
    if recv.as_self_node().is_some() {
        return true;
    }
    let Some(paren) = recv.as_parentheses_node() else {
        return false;
    };
    let Some(body) = paren.body() else {
        return false;
    };
    match body.as_statements_node() {
        Some(stmts) => {
            let stmts = stmts.body();
            stmts.len() == 1
                && stmts
                    .iter()
                    .next()
                    .is_some_and(|s| s.as_self_node().is_some())
        }
        None => body.as_self_node().is_some(),
    }
}

/// The comments after `advance_through_directives`, as `(end, line0)`.
fn associable_comments(src: &SourceFile, comments: &[Comment]) -> Comments {
    use std::sync::LazyLock;
    static MAGIC: LazyLock<Option<onig::Regex>> = LazyLock::new(|| {
        crate::config::regex::compile(
            r"^#\s*(-\*-|)\s*(frozen_string_literal|warn_indent|warn_past_scope):.*\1$",
            0,
        )
        .ok()
    });
    static ENCODING: LazyLock<Option<onig::Regex>> = LazyLock::new(|| {
        crate::config::regex::compile(
            "[\\s#](en)?coding\\s*[:=]\\s*\n          (\n            # Special-case: there's a UTF8-MAC encoding.\n            (utf8-mac)\n          |\n            # Chew the suffix; it's there for emacs compat.\n            ([A-Za-z0-9_-]+?)(-unix|-dos|-mac)\n          |\n            ([A-Za-z0-9_-]+)\n          )\n        ",
            2,
        )
        .ok()
    });
    let text = |i: usize| -> Option<String> {
        comments
            .get(i)
            .map(|c| src.text(c.begin, c.end).into_owned())
    };
    let matches =
        |re: &Option<onig::Regex>, t: &str| re.as_ref().is_some_and(|r| r.find(t).is_some());
    let mut skip = 0;
    if text(skip).is_some_and(|t| t.starts_with("#!")) {
        skip += 1;
    }
    if text(skip).is_some_and(|t| matches(&MAGIC, &t)) {
        skip += 1;
    }
    if text(skip).is_some_and(|t| matches(&ENCODING, &t)) {
        skip += 1;
    }
    let lines = src.line_index();
    comments[skip.min(comments.len())..]
        .iter()
        .map(|c| (c.end, lines.line_of(c.begin)))
        .collect()
}

/// Ruby's `\s` (ASCII).
fn is_space_char(c: char) -> bool {
    matches!(c, ' ' | '\t' | '\n' | '\u{0b}' | '\u{0c}' | '\r')
}

/// `String#strip`: leading whitespace, trailing whitespace and NULs.
fn ruby_strip(s: &str) -> &str {
    s.trim_start_matches(is_space_char)
        .trim_end_matches(|c| is_space_char(c) || c == '\0')
}

/// `String#strip` on bytes.
fn ruby_strip_bytes(s: &[u8]) -> &[u8] {
    let is_space = |c: &u8| matches!(*c, b' ' | b'\t' | b'\n' | 0x0b | 0x0c | b'\r');
    let start = s.iter().position(|c| !is_space(c)).unwrap_or(s.len());
    let s = &s[start..];
    let end = s
        .iter()
        .rposition(|c| !is_space(c) && *c != 0)
        .map_or(0, |i| i + 1);
    &s[..end]
}

/// `String#chomp` without arguments.
fn chomp(s: &[u8]) -> &[u8] {
    if let Some(t) = s.strip_suffix(b"\r\n") {
        t
    } else if let Some(t) = s.strip_suffix(b"\n") {
        t
    } else if let Some(t) = s.strip_suffix(b"\r") {
        t
    } else {
        s
    }
}

/// `gsub(/^ {n}/, '')`: drops `n` spaces at the start of every line. A
/// negative `n` is no interval in Onigmo, so the pattern is the literal
/// text ` {n}`; `n == 0` matches nothing.
fn remove_indentation(s: &[u8], n: i64) -> Vec<u8> {
    if n == 0 {
        return s.to_vec();
    }
    let pat = if n > 0 {
        " ".repeat(n as usize)
    } else {
        format!(" {{{n}}}")
    };
    let pat = pat.as_bytes();
    let mut out = Vec::with_capacity(s.len());
    let mut rest = s;
    loop {
        // At a line start.
        if let Some(r) = rest.strip_prefix(pat) {
            rest = r;
        }
        match rest.iter().position(|&c| c == b'\n') {
            Some(i) => {
                out.extend_from_slice(&rest[..=i]);
                rest = &rest[i + 1..];
            }
            None => {
                out.extend_from_slice(rest);
                break;
            }
        }
    }
    out
}
