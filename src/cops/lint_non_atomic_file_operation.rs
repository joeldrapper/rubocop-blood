//! `Lint/NonAtomicFileOperation`, matched on Prism's AST.
//!
//! Upstream (rubocop 1.92.3) looks at every Parser `send` of a file
//! operation (`mkdir`, `rm`, `remove_dir`, `mkdir_p`, ...) on a constant
//! whose parent is an `if` without an `else` branch and without an
//! `and`/`or` condition, and that has no `force: false` pair anywhere in it.
//! It then takes the first `File`/`FileTest`/`Dir`/`Shell` `exist?`/`exists?`
//! send found anywhere in that `if` (pre-order) and, when that check's first
//! argument equals the operation's, flags the operation (unless it already
//! forces) and the `keyword .. condition` range, correcting the latter.
//! Parser-vs-Prism mapping:
//!
//! * `send` = a Prism CallNode without `&.` (the cop has no `on_csend`) and
//!   without a literal block (Parser wraps those in a `block`, which is then
//!   the `if`'s child). Arguments are Parser's (`&blk` included):
//!   `util::parser_args`; argument equality is Parser `==`
//!   (`util::parser_sexp`).
//! * The `if` = a Prism IfNode (`if`, `elsif`, modifier, ternary) or
//!   UnlessNode. Its Parser children are the predicate and the then-body
//!   when it is a single statement (more statements make a `begin`;
//!   parentheses make a `begin` too, i.e. a ParenthesesNode). The IfNode
//!   or UnlessNode Prism builds for a `case/in` guard (`in pat if cond`)
//!   is Parser's `if_guard`, not an `if`, so it is skipped.
//! * `else_branch` is set when the `else` has a body (an empty `else`
//!   is `nil` in Parser) or there is an `elsif`; a ternary always has one.
//! * The `exist?` search walks the `if` in Parser's child order; it differs
//!   from Prism's only for an `unless ... else` (Parser puts the `else`
//!   body before the `unless` body) and a `case/in` guard (Parser puts the
//!   pattern before the guard).
//! * `(pair (sym :force) (:true/:false))` = an AssocNode (hash, keyword
//!   arguments, hash patterns) whose key is a SymbolNode `force` and whose
//!   value is a TrueNode/FalseNode.
//! * Heredocs (`any_str` with `heredoc?`) = String/InterpolatedString/
//!   XString/InterpolatedXString nodes opened with `<<`; Parser's
//!   `heredoc_end` ends before the terminator's line break, Prism's
//!   `closing_loc` after it.
//! * `contains_comment?` is line based: a comment starting on any line of
//!   the range.
//! * The correction makes upstream's corrector calls; a clobbering one (an
//!   operation that is the condition itself) is upstream's
//!   `Parser::ClobberingError`, reported on the operation's send.

use super::util::ParserEq;
use super::util::{column, is_const, is_global_const, line0, parser_args, send_range};
use crate::config::{Config, CopConfig};
use crate::corrector::Corrector;
use crate::offense::{Offense, Severity};
use ruby_prism::{CallNode, Node, Visit};
use std::collections::HashSet;

pub const COP_NAME: &str = "Lint/NonAtomicFileOperation";

pub const COP: super::Cop = super::Cop {
    status: super::Status::Verified,
    native: Some(&NonAtomicFileOperation),
    notes: "0 diffs: spec corpus, corpus (own/default config), extra fixtures at Ruby 2.7 and 3.4 \
            (modifier/elsif/unless-else/heredoc/comment/disable cases, ClobberingError, CRLF, \
            ISO-8859-1 and Shift_JIS), difftest -a/-A on rails/mastodon/discourse and -A on \
            the spec corpus; argument equality via util::ParserEq",
};

const MAKE_FORCE_METHODS: &[&[u8]] = &[b"makedirs", b"mkdir_p", b"mkpath"];
const MAKE_METHODS: &[&[u8]] = &[b"mkdir"];
const REMOVE_FORCE_METHODS: &[&[u8]] = &[b"rm_f", b"rm_rf"];
const REMOVE_METHODS: &[&[u8]] = &[
    b"remove",
    b"delete",
    b"unlink",
    b"remove_file",
    b"rm",
    b"rmdir",
    b"safe_unlink",
];
const RECURSIVE_REMOVE_METHODS: &[&[u8]] =
    &[b"remove_dir", b"remove_entry", b"remove_entry_secure"];

pub struct NonAtomicFileOperation;

pub struct Cfg;

impl super::NativeCop for NonAtomicFileOperation {
    fn name(&self) -> &'static str {
        COP_NAME
    }

    fn configure(
        &self,
        _cop_config: &CopConfig,
        _config: &Config,
    ) -> Result<Box<dyn super::ConfiguredCop>, String> {
        Ok(Box::new(Cfg))
    }

    fn native_autocorrect(&self) -> bool {
        true
    }
}

impl super::ConfiguredCop for Cfg {
    fn investigate(&self, file: &super::FileContext<'_>) -> Vec<Offense> {
        let index = file.source.line_index();
        let mut comment_lines: Vec<usize> = file
            .parse
            .comments()
            .map(|c| index.line_of(c.location().start() as usize))
            .collect();
        comment_lines.sort_unstable();
        let mut w = Walker {
            file,
            comment_lines,
            seen: HashSet::new(),
            offenses: vec![],
        };
        w.visit(&file.parse.node());
        w.offenses
    }
}

/// A Parser `if` node: a Prism IfNode or UnlessNode.
struct Cond<'pr> {
    node: Node<'pr>,
    /// `loc.keyword` (`if`, `unless`, `elsif`; none for a ternary).
    keyword: Option<(usize, usize)>,
    elsif: bool,
    predicate: Node<'pr>,
    /// The then-body (the `unless` body for an `unless`).
    statements: Option<ruby_prism::StatementsNode<'pr>>,
    has_else_branch: bool,
    end_keyword: Option<(usize, usize)>,
}

fn span(l: &ruby_prism::Location<'_>) -> (usize, usize) {
    (l.start() as usize, l.end() as usize)
}

fn else_has_body(e: Option<ruby_prism::ElseNode<'_>>) -> bool {
    e.is_some_and(|e| e.statements().is_some())
}

fn force_method_name(name: &[u8]) -> bool {
    MAKE_FORCE_METHODS.contains(&name) || REMOVE_FORCE_METHODS.contains(&name)
}

fn file_operation(name: &[u8]) -> bool {
    MAKE_METHODS.contains(&name)
        || force_method_name(name)
        || REMOVE_METHODS.contains(&name)
        || RECURSIVE_REMOVE_METHODS.contains(&name)
}

fn replacement_method(name: &[u8]) -> &[u8] {
    if MAKE_METHODS.contains(&name) {
        b"mkdir_p"
    } else if REMOVE_METHODS.contains(&name) {
        b"rm_f"
    } else if RECURSIVE_REMOVE_METHODS.contains(&name) {
        b"rm_rf"
    } else {
        name
    }
}

struct Walker<'a, 'f> {
    file: &'a super::FileContext<'f>,
    comment_lines: Vec<usize>,
    seen: HashSet<(usize, usize)>,
    offenses: Vec<Offense>,
}

impl Walker<'_, '_> {
    fn on_if(&mut self, cond: &Cond<'_>) {
        // `allowable_use_with_if?`
        let pred = &cond.predicate;
        if pred.as_and_node().is_some() || pred.as_or_node().is_some() || cond.has_else_branch {
            return;
        }
        // The `if`'s Parser children that are sends, in Parser's order.
        let mut sends = vec![];
        if let Some(c) = pred.as_call_node() {
            sends.push(c);
        }
        if let Some(s) = &cond.statements {
            let body = s.body();
            if body.len() == 1
                && let Some(c) = body.iter().next().and_then(|n| n.as_call_node())
            {
                sends.push(c);
            }
        }
        for send in sends {
            self.on_send(&send, cond);
        }
    }

    fn on_send(&mut self, node: &CallNode<'_>, parent: &Cond<'_>) {
        if node.is_safe_navigation()
            || node.block().is_some_and(|b| b.as_block_node().is_some())
            || !file_operation(node.name().as_slice())
            || !node.receiver().is_some_and(|r| is_const(&r))
        {
            return;
        }
        if search_pair(&node.as_node(), false) {
            return;
        }
        let Some(exist) = first_exist_node(&parent.node) else {
            return;
        };
        let eq = self.parser_eq();
        let first = |c: &CallNode<'_>| {
            parser_args(c.arguments(), c.block())
                .first()
                .map(|n| eq.sexp(n))
        };
        if first(&exist) != first(node) {
            return;
        }
        self.register_offense(node, &exist, parent);
    }

    /// Parser `==` for this file's nodes (`__FILE__` is its path, `- 1` a numeric
    /// literal under parser_whitequark, literals transcoded to UTF-8).
    fn parser_eq(&self) -> ParserEq<'_> {
        use std::os::unix::ffi::OsStrExt;
        let enc = self.file.source.encoding();
        ParserEq {
            src: &self.file.source.raw,
            file_path: Some(self.file.path.as_os_str().as_bytes()),
            fold_signed_numeric: self.file.config.parser_engine() != "parser_prism",
            stale_heredoc_hash: false,
            legacy_static_regexp: false,
            it_blocks: false,
            transcoded: !enc.is_binary() && enc.name != "UTF-8",
            numblock: true,
        }
    }

    fn add(&mut self, message: String, begin: usize, end: usize, corrector: Option<Corrector>) {
        let mut o = super::util::offense(
            COP_NAME,
            Severity::Warning,
            message,
            begin,
            end,
            corrector.as_ref().map(|_| vec![]),
        );
        o.corrector = corrector;
        self.offenses.push(o);
    }

    fn register_offense(&mut self, node: &CallNode<'_>, exist: &CallNode<'_>, parent: &Cond<'_>) {
        let name = node.name();
        let name = name.as_slice();
        let force = force_method(node);
        let (nb, ne) = send_range(node);
        if !force && self.seen.insert((nb, ne)) {
            let msg = format!(
                "Use atomic file operation method `FileUtils.{}`.",
                String::from_utf8_lossy(replacement_method(name))
            );
            self.add(msg, nb, ne, None);
        }

        let Some((begin, _)) = parent.keyword else {
            return;
        };
        let end = parent.predicate.location().end() as usize;
        if !self.seen.insert((begin, end)) {
            return;
        }
        let src = self.file.source;
        let (rb, re) = const_name_range(&exist.receiver().unwrap());
        let sel = exist.message_loc().unwrap();
        let msg = format!(
            "Remove unnecessary existence check `{}.{}`.",
            src.text(rb, re),
            src.text(sel.start() as usize, sel.end() as usize)
        );
        if !self.file.enabled_lines(COP_NAME, begin, end) {
            self.add(msg, begin, end, None);
            return;
        }
        if !self.autocorrectable(node, parent) {
            self.add(msg, begin, end, None);
            return;
        }
        match self.autocorrect(node, (begin, end), parent, force) {
            Ok(c) => self.add(msg, begin, end, Some(c)),
            Err(()) => {
                self.file.cop_error(super::CopError {
                    cop: COP_NAME,
                    line: Some(line0(src, nb) as u64 + 1),
                    column: Some(column(src, nb) as u64),
                    class: "Parser::ClobberingError".into(),
                    message: "Parser::Source::TreeRewriter detected clobbering".into(),
                });
            }
        }
    }

    fn autocorrectable(&self, node: &CallNode<'_>, parent: &Cond<'_>) -> bool {
        if parent.elsif {
            return false;
        }
        let Some(end_kw) = parent.end_keyword else {
            // `modifier_form?`
            return true;
        };
        if !self.code_after_end(end_kw) {
            return true;
        }
        if node.closing_loc().is_none_or(|c| c.as_slice() != b")")
            || last_heredoc_end_pos(node).is_some()
        {
            return false;
        }
        let (b, e) = self.body_to_end_range(node, end_kw);
        !self.contains_comment(b, e)
    }

    fn code_after_end(&self, (_, start): (usize, usize)) -> bool {
        let src = &self.file.source.raw;
        let stop = super::util::line_end_of(src, start);
        let rest = &src[start..stop.max(start)];
        let rest: Vec<u8> = rest
            .iter()
            .copied()
            .skip_while(|&b| super::util::is_space(b))
            .collect();
        !(rest.is_empty() || rest[0] == b'#')
    }

    fn body_to_end_range(
        &self,
        node: &CallNode<'_>,
        (_, kw_end): (usize, usize),
    ) -> (usize, usize) {
        let node_end = send_range(node).1;
        let begin = last_heredoc_end_pos(node).map_or(node_end, |h| h.max(node_end));
        (begin, kw_end)
    }

    fn contains_comment(&self, begin: usize, end: usize) -> bool {
        let src = self.file.source;
        let (first, last) = (line0(src, begin), line0(src, end));
        let i = self.comment_lines.partition_point(|&l| l < first);
        self.comment_lines.get(i).is_some_and(|&l| l <= last)
    }

    fn autocorrect(
        &self,
        node: &CallNode<'_>,
        (begin, end): (usize, usize),
        parent: &Cond<'_>,
        force: bool,
    ) -> Result<Corrector, ()> {
        let mut c = Corrector::new(self.file.source.raw.len());
        c.remove(begin, end).map_err(|_| ())?;
        if !force {
            let recv = node.receiver().unwrap();
            let name_loc = match recv.as_constant_path_node() {
                Some(p) => p.name_loc(),
                None => recv.location(),
            };
            c.replace(
                name_loc.start() as usize,
                name_loc.end() as usize,
                "FileUtils",
            )
            .map_err(|_| ())?;
            let sel = node.message_loc().unwrap();
            let name = node.name();
            c.replace(
                sel.start() as usize,
                sel.end() as usize,
                replacement_method(name.as_slice()),
            )
            .map_err(|_| ())?;
            let args = parser_args(node.arguments(), node.block());
            // `require_mode_keyword?`
            if is_global_const(&recv, &[b"Dir"])
                && replacement_method(name.as_slice()) == b"mkdir_p"
                && args.len() == 2
            {
                let last = args[1].location();
                c.insert_before(last.start() as usize, last.end() as usize, "mode: ")
                    .map_err(|_| ())?;
            }
        }
        let node_end = send_range(node).1;
        match parent.end_keyword {
            None => {
                let kw = parent.keyword.unwrap().0;
                c.remove(node_end.min(kw), node_end.max(kw))
                    .map_err(|_| ())?;
            }
            Some(end_kw) => {
                // `end_keyword_range`
                let (b, e) = self.body_to_end_range(node, end_kw);
                let (b, e) = if self.contains_comment(b, e) {
                    end_kw
                } else {
                    (b, e)
                };
                c.remove(b, e).map_err(|_| ())?;
            }
        }
        Ok(c)
    }
}

/// `force_method?`: a forcing method name, or a `force: true` pair in an
/// argument.
fn force_method(node: &CallNode<'_>) -> bool {
    force_method_name(node.name().as_slice())
        || parser_args(node.arguments(), node.block())
            .iter()
            .any(|a| search_pair(a, true))
}

/// The name of the `exist?` receiver (`(const {cbase nil?} $_)`), as a
/// source range.
fn const_name_range(node: &Node<'_>) -> (usize, usize) {
    match node.as_constant_path_node() {
        Some(p) => span(&p.name_loc()),
        None => span(&node.location()),
    }
}

/// `(send (const {cbase nil?} {:FileTest :File :Dir :Shell}) {:exist? :exists?} ...)`
fn exist_send(call: &CallNode<'_>) -> bool {
    !call.is_safe_navigation()
        && matches!(call.name().as_slice(), b"exist?" | b"exists?")
        && call
            .receiver()
            .is_some_and(|r| is_global_const(&r, &[b"FileTest", b"File", b"Dir", b"Shell"]))
}

/// The first `exist?` send in a pre-order walk of `node` in Parser's child
/// order.
fn first_exist_node<'pr>(node: &Node<'pr>) -> Option<CallNode<'pr>> {
    let mut s = ExistSearch { found: None };
    s.visit(node);
    s.found
}

struct ExistSearch<'pr> {
    found: Option<CallNode<'pr>>,
}

impl<'pr> Visit<'pr> for ExistSearch<'pr> {
    fn visit_call_node(&mut self, node: &CallNode<'pr>) {
        if self.found.is_some() {
            return;
        }
        if exist_send(node) {
            self.found = node.as_node().as_call_node();
            return;
        }
        ruby_prism::visit_call_node(self, node);
    }

    fn visit_unless_node(&mut self, node: &ruby_prism::UnlessNode<'pr>) {
        if self.found.is_some() {
            return;
        }
        // Parser: `(if cond else_body unless_body)`.
        self.visit(&node.predicate());
        if let Some(e) = node.else_clause() {
            self.visit_else_node(&e);
        }
        if let Some(s) = node.statements() {
            self.visit_statements_node(&s);
        }
    }

    fn visit_in_node(&mut self, node: &ruby_prism::InNode<'pr>) {
        if self.found.is_some() {
            return;
        }
        // Parser: `(in_pattern pattern (if_guard cond) body)`.
        let pattern = node.pattern();
        let guard = if let Some(i) = pattern.as_if_node() {
            Some((i.predicate(), i.statements()))
        } else {
            pattern
                .as_unless_node()
                .map(|u| (u.predicate(), u.statements()))
        };
        match guard {
            Some((pred, stmts)) => {
                if let Some(s) = stmts {
                    self.visit_statements_node(&s);
                }
                self.visit(&pred);
            }
            None => self.visit(&pattern),
        }
        if let Some(s) = node.statements() {
            self.visit_statements_node(&s);
        }
    }
}

/// `def_node_search` for `(pair (sym :force) (:true))` (or `(:false)`).
fn search_pair(node: &Node<'_>, value: bool) -> bool {
    let mut s = PairSearch {
        value,
        found: false,
    };
    s.visit(node);
    s.found
}

struct PairSearch {
    value: bool,
    found: bool,
}

impl<'pr> Visit<'pr> for PairSearch {
    fn visit_assoc_node(&mut self, node: &ruby_prism::AssocNode<'pr>) {
        let key = node.key();
        let v = node.value();
        let matches = key
            .as_symbol_node()
            .is_some_and(|s| s.unescaped() == b"force")
            && if self.value {
                v.as_true_node().is_some()
            } else {
                v.as_false_node().is_some()
            };
        if matches {
            self.found = true;
            return;
        }
        ruby_prism::visit_assoc_node(self, node);
    }
}

/// `last_heredoc_end_pos`: the end of the last heredoc terminator among the
/// send's descendants.
fn last_heredoc_end_pos(node: &CallNode<'_>) -> Option<usize> {
    let mut s = HeredocSearch { max: None };
    s.visit_call_node(node);
    s.max
}

struct HeredocSearch {
    max: Option<usize>,
}

impl HeredocSearch {
    fn note(
        &mut self,
        opening: Option<ruby_prism::Location<'_>>,
        closing: Option<ruby_prism::Location<'_>>,
    ) {
        if !opening.is_some_and(|o| o.as_slice().starts_with(b"<<")) {
            return;
        }
        let Some(c) = closing else {
            return;
        };
        let text = c.as_slice();
        let mut end = c.end() as usize;
        if text.ends_with(b"\r\n") {
            end -= 2;
        } else if text.ends_with(b"\n") {
            end -= 1;
        }
        self.max = Some(self.max.map_or(end, |m| m.max(end)));
    }
}

impl<'pr> Visit<'pr> for HeredocSearch {
    fn visit_string_node(&mut self, node: &ruby_prism::StringNode<'pr>) {
        self.note(node.opening_loc(), node.closing_loc());
        ruby_prism::visit_string_node(self, node);
    }

    fn visit_interpolated_string_node(&mut self, node: &ruby_prism::InterpolatedStringNode<'pr>) {
        self.note(node.opening_loc(), node.closing_loc());
        ruby_prism::visit_interpolated_string_node(self, node);
    }

    fn visit_x_string_node(&mut self, node: &ruby_prism::XStringNode<'pr>) {
        self.note(Some(node.opening_loc()), Some(node.closing_loc()));
        ruby_prism::visit_x_string_node(self, node);
    }

    fn visit_interpolated_x_string_node(
        &mut self,
        node: &ruby_prism::InterpolatedXStringNode<'pr>,
    ) {
        self.note(Some(node.opening_loc()), Some(node.closing_loc()));
        ruby_prism::visit_interpolated_x_string_node(self, node);
    }
}

impl<'pr> Visit<'pr> for Walker<'_, '_> {
    fn visit_if_node(&mut self, node: &ruby_prism::IfNode<'pr>) {
        let has_else_branch = match node.subsequent() {
            None => false,
            Some(s) => s.as_if_node().is_some() || else_has_body(s.as_else_node()),
        };
        self.on_if(&Cond {
            node: node.as_node(),
            keyword: node.if_keyword_loc().map(|l| span(&l)),
            elsif: node
                .if_keyword_loc()
                .is_some_and(|l| l.as_slice() == b"elsif"),
            predicate: node.predicate(),
            statements: node.statements(),
            has_else_branch,
            end_keyword: node.end_keyword_loc().map(|l| span(&l)),
        });
        ruby_prism::visit_if_node(self, node);
    }

    fn visit_unless_node(&mut self, node: &ruby_prism::UnlessNode<'pr>) {
        self.on_if(&Cond {
            node: node.as_node(),
            keyword: Some(span(&node.unless_keyword_loc())),
            elsif: false,
            predicate: node.predicate(),
            statements: node.statements(),
            has_else_branch: else_has_body(node.else_clause()),
            end_keyword: node.end_keyword_loc().map(|l| span(&l)),
        });
        ruby_prism::visit_unless_node(self, node);
    }

    fn visit_in_node(&mut self, node: &ruby_prism::InNode<'pr>) {
        // A guard's IfNode/UnlessNode is Parser's `if_guard`: visit its
        // parts without treating it as an `if`.
        let pattern = node.pattern();
        if let Some(i) = pattern.as_if_node() {
            self.visit(&i.predicate());
            if let Some(s) = i.statements() {
                self.visit_statements_node(&s);
            }
        } else if let Some(u) = pattern.as_unless_node() {
            self.visit(&u.predicate());
            if let Some(s) = u.statements() {
                self.visit_statements_node(&s);
            }
        } else {
            self.visit(&pattern);
        }
        if let Some(s) = node.statements() {
            self.visit_statements_node(&s);
        }
    }
}
