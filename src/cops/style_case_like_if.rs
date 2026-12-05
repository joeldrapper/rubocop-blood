//! `Style/CaseLikeIf`, matched directly on Prism's AST.
//!
//! Upstream (rubocop 1.92.3) works on `on_if`: an `if` (not `unless`, not
//! an `elsif`, not a modifier or a ternary) whose `else` branch is an
//! `elsif`, with at least `MinBranchesCount` `if`/`elsif` branches. In Prism
//! that is an `IfNode` whose keyword is `if` and whose `subsequent` is an
//! `IfNode` (every `IfNode` in a `subsequent` chain is an `elsif`; a
//! ternary's or a modifier's never is).
//!
//! The conditions are read through Parser's node shapes:
//!
//! * `begin` (parentheses) is a `ParenthesesNode`; its children are the
//!   statements of its body (none for `()`, where upstream's
//!   `children.first`/`children.last` is `nil`).
//! * `or` is an `OrNode` (`||` and `or`).
//! * `match_with_lvasgn` is a `MatchWriteNode`, and also the `CallNode` of
//!   `/re/ =~ x` (an operator `=~` whose receiver is a regexp literal
//!   without interpolation; with the Parser gem below Ruby 3.3, an
//!   interpolated regexp made only of string literals too: Parser's
//!   `static_regexp_node`). Its children are the call's receiver and
//!   argument.
//! * `send` is any other `CallNode`, unless it uses `&.` (a `csend`), has a
//!   literal block (a `block` node) or, under the Parser gem, is a sign
//!   folded into a numeric literal (`- 1`, an `int`). Its first argument
//!   counts a `&blk` block pass ([`util::parser_args`]).
//! * `literal?` is a Prism literal node (strings, symbols, numbers, arrays,
//!   hashes including keyword hashes, regexps, ranges, `true`/`false`/`nil`,
//!   `__FILE__`, `__LINE__`, a folded `- 1` under the Parser gem).
//! * `const` is a `ConstantReadNode`/`ConstantPathNode` (name: its last
//!   segment), or `__ENCODING__` (`Encoding::UTF_8`); the Parser gem makes
//!   a name starting with a non-ASCII letter a `send`.
//!
//! Node `==` is Parser's structural equality,
//! [`style_redundant_self_assignment::parser_eq`], with the enclosing
//! method's anonymous-argument forwarding.
//!
//! Upstream calls methods on `nil` in a few malformed-for-this-cop shapes
//! (`()` as a condition or operand, `x.match` or `match(y)` without a
//! receiver or argument, `eql?(y)`/`x.==` without one): the callback raises
//! `NoMethodError`, which the commissioner reports; we report the same
//! error and add no offense for that `if`.
//!
//! `regexp_with_named_captures?` asks `regexp_parser` for named groups of
//! the regexp source (interpolations blanked): here a scan for `(?<name>` and
//! `(?'name'` outside escapes, character classes, `(?#...)` comments and,
//! with `/x`, `#` comments.
//!
//! The correction inserts `case <target>\n<indent>` before the `if` and
//! replaces each branch's keyword through its condition by `when <conds>`.

use super::style_redundant_self_assignment::parser_eq;
use super::util;
use crate::corrector::Corrector;
use crate::offense::{Offense, Severity};
use ruby_prism::{CallNode, Node, Visit};

pub const COP_NAME: &str = "Style/CaseLikeIf";
pub const COP: super::Cop = super::Cop {
    native: Some(&CaseLikeIf),
    status: super::Status::Verified,
    notes: "0 diffs: spec corpus, 10 real-world runs, MinBranchesCount 1/2/4/5 on default repos, edge cases (Ruby 2.7, 3.4, 3.3 parser_whitequark), difftest -a/-A on rails/mastodon/discourse; difftest -A on the rubocop specs; ISO-8859-1 fixture",
};

const MSG: &str = "Convert `if-elsif` to `case-when`.";

/// The native-cop hook ([`super::NativeCop`]).
pub struct CaseLikeIf;

impl super::NativeCop for CaseLikeIf {
    fn name(&self) -> &'static str {
        COP_NAME
    }

    fn configure(
        &self,
        cop_config: &crate::config::CopConfig,
        config: &crate::config::Config,
    ) -> Result<Box<dyn super::ConfiguredCop>, String> {
        use crate::config::Value;
        // `cop_config['MinBranchesCount'] || 3`, which must be a positive
        // Integer (upstream raises otherwise, when it gets to check one).
        let min = match cop_config.get("MinBranchesCount") {
            None | Some(Value::Nil) | Some(Value::Bool(false)) => 3,
            Some(Value::Int(i)) if *i > 0 => *i as usize,
            Some(v) => return Err(format!("MinBranchesCount {}", v.inspect())),
        };
        Ok(Box::new(Configured {
            min,
            engine: parser_eq::Engine::from_config(config),
        }))
    }

    fn native_autocorrect(&self) -> bool {
        true
    }
}

struct Configured {
    min: usize,
    engine: parser_eq::Engine,
}

impl super::ConfiguredCop for Configured {
    fn investigate(&self, file: &super::FileContext<'_>) -> Vec<Offense> {
        use std::os::unix::ffi::OsStrExt;
        let path = file.path.as_os_str().as_bytes();
        let mut v = Checker {
            file,
            src: &file.source.raw,
            min: self.min,
            whitequark: matches!(self.engine, parser_eq::Engine::Whitequark(_)),
            static_interpolated_match: matches!(
                self.engine,
                parser_eq::Engine::Whitequark(v) if v < 3.3
            ),
            eq: parser_eq::Options {
                source: &file.source.raw,
                path,
                engine: self.engine,
                forwarding: 0,
            },
            offenses: vec![],
        };
        v.visit(&file.parse.node());
        v.offenses
    }
}

/// Upstream's `NoMethodError` on `nil`: the method it called.
struct Crash(&'static str);

/// A Parser node shape (see the module docs).
enum Shape<'pr> {
    Begin(Vec<Node<'pr>>),
    Or(Node<'pr>, Node<'pr>),
    MatchWithLvasgn(Node<'pr>, Option<Node<'pr>>),
    Send(CallNode<'pr>),
    Other,
}

struct Checker<'a, 'f> {
    file: &'a super::FileContext<'f>,
    src: &'a [u8],
    min: usize,
    /// The Parser gem builds the AST (`- 1` is an `int`).
    whitequark: bool,
    /// The Parser gem below 3.3: `/#{"a"}/ =~ x` is a `match_with_lvasgn`.
    static_interpolated_match: bool,
    eq: parser_eq::Options<'a>,
    offenses: Vec<Offense>,
}

/// Children of a Parser `begin` for parentheses.
fn begin_children<'pr>(p: &ruby_prism::ParenthesesNode<'pr>) -> Vec<Node<'pr>> {
    match p.body() {
        None => vec![],
        Some(b) => match b.as_statements_node() {
            Some(s) => s.body().iter().collect(),
            None => vec![b],
        },
    }
}

fn first_argument<'pr>(call: &CallNode<'pr>) -> Option<Node<'pr>> {
    util::parser_args(call.arguments(), call.block())
        .into_iter()
        .next()
}

fn is_regexp(n: &Node<'_>) -> bool {
    n.as_regular_expression_node().is_some()
        || n.as_interpolated_regular_expression_node().is_some()
}

fn is_range(n: &Node<'_>) -> bool {
    n.as_range_node().is_some()
}

/// Parser's `static_string` over the parts of an interpolated regexp.
fn static_parts(parts: ruby_prism::NodeList<'_>) -> bool {
    fn static_node(n: &Node<'_>) -> bool {
        if n.as_string_node().is_some() {
            return true;
        }
        if let Some(e) = n.as_embedded_statements_node() {
            return e
                .statements()
                .is_none_or(|s| s.body().iter().all(|c| static_node(&c)));
        }
        if let Some(p) = n.as_parentheses_node() {
            return begin_children(&p).iter().all(static_node);
        }
        false
    }
    parts.iter().all(|p| static_node(&p))
}

/// The name of a Parser `const` node. The Parser gem lexes a name starting
/// with a non-ASCII letter (`École`) as a method call, not a constant.
fn const_name(n: &Node<'_>, whitequark: bool) -> Option<Vec<u8>> {
    let name = if let Some(c) = n.as_constant_read_node() {
        Some(c.name().as_slice().to_vec())
    } else {
        n.as_constant_path_node()
            .map(|c| c.name().map(|n| n.as_slice().to_vec()).unwrap_or_default())
    };
    if let Some(name) = name {
        return (!whitequark || name.first().is_none_or(u8::is_ascii)).then_some(name);
    }
    if n.as_source_encoding_node().is_some() {
        return Some(b"UTF_8".to_vec());
    }
    None
}

/// `const_reference?`: a constant with an all-upper-case name longer than
/// one character.
fn const_reference(n: &Node<'_>, whitequark: bool) -> bool {
    let Some(name) = const_name(n, whitequark) else {
        return false;
    };
    let name = String::from_utf8_lossy(&name);
    name.chars().count() > 1 && name.chars().all(|c| c.to_uppercase().eq([c]))
}

/// `class_reference?`: a constant whose name has a lower-case letter.
fn class_reference(n: &Node<'_>, whitequark: bool) -> bool {
    const_name(n, whitequark).is_some_and(|name| {
        String::from_utf8_lossy(&name)
            .chars()
            .any(crate::unicode::is_lower)
    })
}

impl<'a, 'f> Checker<'a, 'f> {
    fn shape<'pr>(&self, n: &Node<'pr>) -> Shape<'pr> {
        if let Some(p) = n.as_parentheses_node() {
            return Shape::Begin(begin_children(&p));
        }
        if let Some(o) = n.as_or_node() {
            return Shape::Or(o.left(), o.right());
        }
        if let Some(m) = n.as_match_write_node() {
            let call = m.call();
            return match call.receiver() {
                Some(r) => Shape::MatchWithLvasgn(r, first_argument(&call)),
                None => Shape::Other,
            };
        }
        let Some(call) = n.as_call_node() else {
            return Shape::Other;
        };
        if call.is_safe_navigation() || util::literal_block(&call).is_some() {
            return Shape::Other;
        }
        if self.whitequark && util::signed_numeric(&call).is_some() {
            return Shape::Other;
        }
        if call.name().as_slice() == b"=~"
            && call.call_operator_loc().is_none()
            && let Some(r) = call.receiver()
        {
            let static_regexp = r.as_regular_expression_node().is_some()
                || (self.static_interpolated_match
                    && r.as_interpolated_regular_expression_node()
                        .is_some_and(|i| static_parts(i.parts())));
            if static_regexp {
                return Shape::MatchWithLvasgn(r, first_argument(&call));
            }
        }
        Shape::Send(call)
    }

    /// `literal?`.
    fn is_literal(&self, n: &Node<'_>) -> bool {
        n.as_string_node().is_some()
            || n.as_interpolated_string_node().is_some()
            || n.as_x_string_node().is_some()
            || n.as_interpolated_x_string_node().is_some()
            || n.as_integer_node().is_some()
            || n.as_float_node().is_some()
            || n.as_rational_node().is_some()
            || n.as_imaginary_node().is_some()
            || n.as_symbol_node().is_some()
            || n.as_interpolated_symbol_node().is_some()
            || n.as_array_node().is_some()
            || n.as_hash_node().is_some()
            || n.as_keyword_hash_node().is_some()
            || is_regexp(n)
            || is_range(n)
            || n.as_true_node().is_some()
            || n.as_false_node().is_some()
            || n.as_nil_node().is_some()
            || n.as_source_file_node().is_some()
            || n.as_source_line_node().is_some()
            || (self.whitequark
                && n.as_call_node()
                    .is_some_and(|c| util::signed_numeric(&c).is_some()))
    }

    /// `deparenthesize`.
    fn deparenthesize<'pr>(&self, n: Option<Node<'pr>>) -> Result<Node<'pr>, Crash> {
        let mut n = n.ok_or(Crash("begin_type?"))?;
        while let Some(p) = n.as_parentheses_node() {
            n = begin_children(&p).pop().ok_or(Crash("begin_type?"))?;
        }
        Ok(n)
    }

    fn find_target<'pr>(&self, n: Option<Node<'pr>>) -> Result<Option<Node<'pr>>, Crash> {
        let n = n.ok_or(Crash("type"))?;
        match self.shape(&n) {
            Shape::Begin(c) => self.find_target(c.into_iter().next()),
            Shape::Or(lhs, _) => self.find_target(Some(lhs)),
            Shape::MatchWithLvasgn(lhs, rhs) => Ok(if is_regexp(&lhs) {
                rhs
            } else if rhs.as_ref().is_some_and(is_regexp) {
                Some(lhs)
            } else {
                None
            }),
            Shape::Send(call) => self.find_target_in_send(&call),
            Shape::Other => Ok(None),
        }
    }

    fn find_target_in_send<'pr>(&self, call: &CallNode<'pr>) -> Result<Option<Node<'pr>>, Crash> {
        let receiver = call.receiver();
        let argument = first_argument(call);
        Ok(match call.name().as_slice() {
            b"is_a?" => receiver,
            b"==" | b"eql?" | b"equal?" => {
                let (Some(argument), Some(receiver)) = (argument, receiver) else {
                    return Ok(None);
                };
                if self.is_literal(&argument) || const_reference(&argument, self.whitequark) {
                    Some(receiver)
                } else if self.is_literal(&receiver) || const_reference(&receiver, self.whitequark)
                {
                    Some(argument)
                } else {
                    None
                }
            }
            b"===" => argument,
            b"include?" | b"cover?" => {
                if receiver.is_none() {
                    return Ok(None);
                }
                if is_range(&self.deparenthesize(receiver)?) {
                    argument
                } else {
                    None
                }
            }
            b"match" | b"match?" | b"=~" => {
                let Some(receiver) = receiver else {
                    return Ok(None);
                };
                if is_regexp(&receiver) {
                    argument
                } else if is_regexp(argument.as_ref().ok_or(Crash("regexp_type?"))?) {
                    Some(receiver)
                } else {
                    None
                }
            }
            _ => None,
        })
    }

    /// `collect_conditions`: whether the branch is convertible.
    fn collect_conditions<'pr>(
        &self,
        n: Option<Node<'pr>>,
        target: &parser_eq::Val,
        out: &mut Vec<Node<'pr>>,
    ) -> Result<bool, Crash> {
        let n = n.ok_or(Crash("type"))?;
        let condition = match self.shape(&n) {
            Shape::Begin(c) => return self.collect_conditions(c.into_iter().next(), target, out),
            Shape::Or(lhs, rhs) => {
                return Ok(self.collect_conditions(Some(lhs), target, out)?
                    && self.collect_conditions(Some(rhs), target, out)?);
            }
            Shape::MatchWithLvasgn(lhs, rhs) => self.binary_op(Some(lhs), rhs, target)?,
            Shape::Send(call) => self.condition_from_send(&call, target)?,
            Shape::Other => None,
        };
        Ok(match condition {
            Some(c) => {
                out.push(c);
                true
            }
            None => false,
        })
    }

    fn eq(&self, n: Option<&Node<'_>>, target: &parser_eq::Val) -> bool {
        n.is_some_and(|n| parser_eq::lower(&self.eq, n) == *target)
    }

    fn condition_from_send<'pr>(
        &self,
        call: &CallNode<'pr>,
        target: &parser_eq::Val,
    ) -> Result<Option<Node<'pr>>, Crash> {
        let receiver = call.receiver();
        let argument = first_argument(call);
        Ok(match call.name().as_slice() {
            b"is_a?" => argument.filter(|_| self.eq(receiver.as_ref(), target)),
            b"==" | b"eql?" | b"equal?" => self
                .binary_op(receiver, argument, target)?
                .filter(|c| !class_reference(c, self.whitequark)),
            b"=~" | b"match" | b"match?" => self.binary_op(receiver, argument, target)?,
            b"===" => receiver.filter(|_| self.eq(argument.as_ref(), target)),
            b"include?" | b"cover?" => {
                if receiver.is_none() {
                    return Ok(None);
                }
                let receiver = self.deparenthesize(receiver)?;
                (is_range(&receiver) && self.eq(argument.as_ref(), target)).then_some(receiver)
            }
            _ => None,
        })
    }

    fn binary_op<'pr>(
        &self,
        lhs: Option<Node<'pr>>,
        rhs: Option<Node<'pr>>,
        target: &parser_eq::Val,
    ) -> Result<Option<Node<'pr>>, Crash> {
        let lhs = self.deparenthesize(lhs)?;
        let rhs = self.deparenthesize(rhs)?;
        Ok(if self.eq(Some(&lhs), target) {
            Some(rhs)
        } else if self.eq(Some(&rhs), target) {
            Some(lhs)
        } else {
            None
        })
    }

    /// `regexp_with_working_captures?`.
    fn regexp_with_working_captures(&self, n: &Node<'_>) -> Result<bool, Crash> {
        Ok(match self.shape(n) {
            Shape::MatchWithLvasgn(lhs, _) => self.regexp_with_named_captures(&lhs),
            Shape::Send(call) if call.name().as_slice() == b"match" => {
                for n in [call.receiver(), first_argument(&call)] {
                    if self.regexp_with_named_captures(n.as_ref().ok_or(Crash("regexp_type?"))?) {
                        return Ok(true);
                    }
                }
                false
            }
            _ => false,
        })
    }

    /// `regexp_with_named_captures?`.
    fn regexp_with_named_captures(&self, n: &Node<'_>) -> bool {
        let text = |b: u32, e: u32| self.file.source.text(b as usize, e as usize).into_owned();
        if let Some(r) = n.as_regular_expression_node() {
            let c = r.content_loc();
            return named_captures(&text(c.start(), c.end()), r.is_extended());
        }
        let Some(r) = n.as_interpolated_regular_expression_node() else {
            return false;
        };
        let mut source = String::new();
        for p in r.parts().iter() {
            let loc = p.location();
            if p.as_embedded_statements_node().is_some() {
                let len = text(loc.start(), loc.end()).chars().count();
                source.extend(std::iter::repeat_n(' ', len));
            } else if let Some(v) = p.as_embedded_variable_node() {
                let l = v.variable().location();
                source.push_str(&text(l.start(), l.end()));
            } else {
                source.push_str(&text(loc.start(), loc.end()));
            }
        }
        named_captures(&source, r.is_extended())
    }

    fn check(&mut self, node: &ruby_prism::IfNode<'_>) {
        let Some(kw) = node.if_keyword_loc() else {
            return;
        };
        if kw.as_slice() != b"if" {
            return;
        }
        // The `if` and its `elsif`s.
        let mut chain = vec![node.as_node().as_if_node().expect("if node")];
        while let Some(next) = chain
            .last()
            .unwrap()
            .subsequent()
            .and_then(|s| s.as_if_node())
        {
            chain.push(next);
        }
        if chain.len() < 2 || chain.len() < self.min {
            return;
        }
        let begin = node.location().start() as usize;
        let end = node.location().end() as usize;
        match self.convert(&chain) {
            Ok(Some((target, conditions))) => {
                let mut c = Corrector::new(self.src.len());
                let mut insert = b"case ".to_vec();
                let t = target.location();
                self.file
                    .source
                    .buffer_bytes(t.start() as usize, t.end() as usize, &mut insert);
                insert.push(b'\n');
                insert.extend(std::iter::repeat_n(
                    b' ',
                    util::column(self.file.source, begin),
                ));
                let _ = c.insert_before(begin, end, insert);
                for (branch, conds) in chain.iter().zip(&conditions) {
                    let kw = branch.if_keyword_loc().expect("if/elsif keyword");
                    let mut text = b"when ".to_vec();
                    for (i, cond) in conds.iter().enumerate() {
                        if i > 0 {
                            text.extend_from_slice(b", ");
                        }
                        let l = cond.location();
                        self.file.source.buffer_bytes(
                            l.start() as usize,
                            l.end() as usize,
                            &mut text,
                        );
                    }
                    let cond_end = branch.predicate().location().end() as usize;
                    let _ = c.replace(kw.start() as usize, cond_end, text);
                }
                let mut o =
                    util::offense(COP_NAME, Severity::Convention, MSG.into(), begin, end, None);
                o.correctable = true;
                o.corrector = Some(c);
                self.offenses.push(o);
            }
            Ok(None) => {}
            Err(Crash(method)) => {
                let (line, column) = self.file.source.line_index().line_col(begin);
                self.file.cop_error(super::CopError {
                    cop: COP_NAME,
                    line: Some(line as u64),
                    column: Some(column as u64),
                    class: "NoMethodError".into(),
                    message: format!("undefined method `{method}' for nil"),
                });
            }
        }
    }

    /// `on_if` past `should_check?`: the target and each branch's
    /// conditions when the chain is convertible.
    #[allow(clippy::type_complexity)]
    fn convert<'pr>(
        &self,
        chain: &[ruby_prism::IfNode<'pr>],
    ) -> Result<Option<(Node<'pr>, Vec<Vec<Node<'pr>>>)>, Crash> {
        let Some(target) = self.find_target(Some(chain[0].predicate()))? else {
            return Ok(None);
        };
        let target_val = parser_eq::lower(&self.eq, &target);
        let mut all = vec![];
        for branch in chain {
            let cond = branch.predicate();
            if self.regexp_with_working_captures(&cond)? {
                return Ok(None);
            }
            let mut conds = vec![];
            if !self.collect_conditions(Some(cond), &target_val, &mut conds)? {
                return Ok(None);
            }
            all.push(conds);
        }
        Ok(Some((target, all)))
    }
}

/// Whether `regexp_parser` finds a named group in the regexp source
/// `source` (`extended`: the `x` option).
fn named_captures(source: &str, extended: bool) -> bool {
    let c: Vec<char> = source.chars().collect();
    let mut i = 0;
    while i < c.len() {
        match c[i] {
            '\\' => i += 2,
            '[' => {
                // A character class, possibly nested; a `]` right after the
                // opening (or its `^`) is literal.
                let mut depth = 0;
                loop {
                    if i >= c.len() {
                        return false;
                    }
                    match c[i] {
                        '\\' => i += 1,
                        '[' => {
                            depth += 1;
                            if c.get(i + 1) == Some(&'^') {
                                i += 1;
                            }
                            if c.get(i + 1) == Some(&']') {
                                i += 1;
                            }
                        }
                        ']' => {
                            depth -= 1;
                            if depth == 0 {
                                break;
                            }
                        }
                        _ => {}
                    }
                    i += 1;
                }
                i += 1;
            }
            '#' if extended => {
                while i < c.len() && c[i] != '\n' {
                    i += 1;
                }
            }
            '(' if c.get(i + 1) == Some(&'?') => {
                match c.get(i + 2) {
                    Some('#') => {
                        while i < c.len() && c[i] != ')' {
                            if c[i] == '\\' {
                                i += 1;
                            }
                            i += 1;
                        }
                    }
                    Some('<')
                        if !matches!(c.get(i + 3), Some('=' | '!'))
                            && group_name(&c[i + 3..], '>') =>
                    {
                        return true;
                    }
                    Some('\'') if group_name(&c[i + 3..], '\'') => return true,
                    _ => {}
                }
                i += 1;
            }
            _ => i += 1,
        }
    }
    false
}

/// A non-empty group name closed by `close`.
fn group_name(rest: &[char], close: char) -> bool {
    let len = rest
        .iter()
        .take_while(|&&ch| crate::unicode::is_word(ch))
        .count();
    len > 0 && rest.get(len) == Some(&close)
}

impl<'pr> Visit<'pr> for Checker<'_, '_> {
    fn visit_if_node(&mut self, node: &ruby_prism::IfNode<'pr>) {
        self.check(node);
        ruby_prism::visit_if_node(self, node);
    }

    fn visit_def_node(&mut self, node: &ruby_prism::DefNode<'pr>) {
        let outer = self.eq.forwarding;
        if let Some(r) = node.receiver() {
            self.visit(&r);
        }
        if let Some(p) = node.parameters() {
            self.visit(&p.as_node());
        }
        self.eq.forwarding = parser_eq::def_forwarding(node.parameters());
        if let Some(b) = node.body() {
            self.visit(&b);
        }
        self.eq.forwarding = outer;
    }

    fn visit_class_node(&mut self, node: &ruby_prism::ClassNode<'pr>) {
        self.visit(&node.constant_path());
        if let Some(s) = node.superclass() {
            self.visit(&s);
        }
        let outer = std::mem::take(&mut self.eq.forwarding);
        if let Some(b) = node.body() {
            self.visit(&b);
        }
        self.eq.forwarding = outer;
    }

    fn visit_module_node(&mut self, node: &ruby_prism::ModuleNode<'pr>) {
        let outer = std::mem::take(&mut self.eq.forwarding);
        ruby_prism::visit_module_node(self, node);
        self.eq.forwarding = outer;
    }

    fn visit_singleton_class_node(&mut self, node: &ruby_prism::SingletonClassNode<'pr>) {
        self.visit(&node.expression());
        let outer = std::mem::take(&mut self.eq.forwarding);
        if let Some(b) = node.body() {
            self.visit(&b);
        }
        self.eq.forwarding = outer;
    }
}

#[cfg(test)]
mod tests {
    use super::named_captures;

    #[test]
    fn named_groups() {
        assert!(named_captures("(?<a>x)", false));
        assert!(named_captures("x(?'name'y)", false));
        assert!(!named_captures("(?<=a)b(?<!c)", false));
        assert!(!named_captures("\\(?<a>x)", false));
        assert!(!named_captures("[(?<a>x)]", false));
        assert!(!named_captures("(?#(?<a>x))", false));
        assert!(!named_captures("# (?<a>x)\n", true));
        assert!(named_captures("# (?<a>x)\n", false));
        assert!(!named_captures("(x)", false));
    }
}
