//! `Style/EvalWithLocation`, matched directly on Prism's AST.
//!
//! Upstream (rubocop 1.92.3) runs `on_send` (no `on_csend`) on every
//! `eval`/`class_eval`/`module_eval`/`instance_eval` whose first argument is
//! a `str`/`dstr`, and checks the file and line arguments after it (after the
//! binding for `eval`, which must have no receiver or a `Kernel`/`::Kernel`
//! one). In Prism terms:
//!
//! * The `send` is a `CallNode` without `&.`; its offense range is the
//!   Parser `send` ([`util::send_range`]: without a literal block).
//! * Parser's arguments include the `block_pass` (`&blk`), which Prism
//!   keeps in `CallNode#block` ([`util::parser_args`]): it counts for
//!   `first_argument`, `last_argument` and the file/line positions.
//! * `str`/`dstr` are `StringNode` (also `?a` and heredocs),
//!   `InterpolatedStringNode` and `SourceFileNode` (`__FILE__` is a `str`).
//!   `special_file_keyword?` is a `SourceFileNode`, `special_line_keyword?`
//!   a `SourceLineNode` (`__LINE__` is an `int` whose source is `__LINE__`).
//! * `heredoc?` is an opening starting with `<<`; `heredoc_body.first_line`
//!   is the line of the body's start (`content_loc`, or the first part).
//! * `variable?` is `lvar`/`ivar`/`cvar`/`gvar` (including `it` and `_1`).
//!   `send_type?` is a `CallNode` without `&.`, without a literal block
//!   (that is a Parser `block`), and, under parser_whitequark only, not
//!   `- 1`/`+ 1` (a sign, whitespace and a numeric literal, which the Parser
//!   gem lexes as one literal, [`util::signed_numeric`]; Prism's
//!   translation, the default from Ruby 3.3, keeps the `-@`/`+@` send).
//! * `line_with_offset?` is `(send __LINE__ sign (int n))` or
//!   `(send (int n) sign __LINE__)`, exactly one argument, no block pass.
//! * `__LINE__` is also an `int` whose value is its own line, so the
//!   `(int %2)` of `line_with_offset?` matches it (quirk reproduced).
//! * Messages quote `node.source`, which Parser takes from the
//!   CRLF-normalized buffer ([`SourceFile::text`]).
//!
//! Corrections: the file and line offenses `replace` their node; a missing
//! location inserts after the end of the last argument (`insert_after` on
//! an empty range, so it goes through a [`Corrector`]). `eval` with no
//! binding gets no correction.

use crate::corrector::Corrector;
use crate::offense::{Edit, Offense, Severity};
use crate::rstring::State;
use crate::source::{Quote, SourceFile};
use ruby_prism::{CallNode, Node, Visit};

use super::util;

pub const COP_NAME: &str = "Style/EvalWithLocation";

/// This cop's entry ([`super::Cop`]).
pub const COP: super::Cop = super::Cop {
    status: super::Status::Verified,
    native: Some(&EvalWithLocation),
    notes: "0 diffs on the spec corpus, 5 repos (src + default), difftest -a/-A (rails, mastodon, discourse, rubocop specs) and an ISO-8859-1 fixture at Ruby 2.7 and 3.4; block-pass arguments count as Parser arguments, as upstream; `__LINE__` is an `int` whose value is its line, so `(int %2)` in `line_with_offset?` matches it (`__LINE__ + __LINE__` on line 1 with a heredoc body on line 2 is accepted)",
};

/// The native-cop hook ([`super::NativeCop`]).
pub struct EvalWithLocation;

const MSG_EVAL: &str = "Pass a binding, `__FILE__`, and `__LINE__` to `eval`.";

impl super::NativeCop for EvalWithLocation {
    fn name(&self) -> &'static str {
        COP_NAME
    }

    fn configure(
        &self,
        _cop_config: &crate::config::CopConfig,
        config: &crate::config::Config,
    ) -> Result<Box<dyn super::ConfiguredCop>, String> {
        // The cop reads no parameters; `Severity` and `AutoCorrect` are
        // applied by the runner.
        Ok(Box::new(Configured {
            fold_signed_numeric: config.parser_engine() == "parser_whitequark",
        }))
    }

    fn native_autocorrect(&self) -> bool {
        true
    }
}

struct Configured {
    /// parser_whitequark lexes `- 1` as one literal (`(int -1)`); Prism's
    /// translation keeps the `-@` send.
    fold_signed_numeric: bool,
}

impl super::ConfiguredCop for Configured {
    fn investigate(&self, file: &super::FileContext<'_>) -> Vec<Offense> {
        check(file.source, &file.parse.node(), self.fold_signed_numeric)
    }
}

/// Runs the cop over one parsed file.
pub fn check(source: &SourceFile, root: &Node<'_>, fold: bool) -> Vec<Offense> {
    let mut v = Checker {
        source,
        fold,
        offenses: vec![],
    };
    v.visit(root);
    v.offenses
}

struct Checker<'a> {
    source: &'a SourceFile,
    fold: bool,
    offenses: Vec<Offense>,
}

impl<'pr> Visit<'pr> for Checker<'_> {
    fn visit_call_node(&mut self, node: &CallNode<'pr>) {
        self.on_send(node);
        ruby_prism::visit_call_node(self, node);
    }
}

/// `special_file_keyword?`: a `str` whose source is `__FILE__`.
fn is_file_keyword(node: &Node<'_>) -> bool {
    node.as_source_file_node().is_some()
}

/// `special_line_keyword?`: an `int` whose source is `__LINE__`.
fn is_line_keyword(node: &Node<'_>) -> bool {
    node.as_source_line_node().is_some()
}

/// `str_type?` or `dstr_type?`.
fn is_str_or_dstr(node: &Node<'_>) -> bool {
    node.as_string_node().is_some()
        || node.as_interpolated_string_node().is_some()
        || node.as_source_file_node().is_some()
}

/// `variable?`: `lvar`, `ivar`, `cvar` or `gvar`.
fn is_variable(node: &Node<'_>) -> bool {
    node.as_local_variable_read_node().is_some()
        || node.as_it_local_variable_read_node().is_some()
        || node.as_instance_variable_read_node().is_some()
        || node.as_class_variable_read_node().is_some()
        || node.as_global_variable_read_node().is_some()
}

/// The call when the node is a Parser `send`.
fn as_send<'pr>(node: &Node<'pr>, fold: bool) -> Option<CallNode<'pr>> {
    let call = node.as_call_node()?;
    if call.is_safe_navigation()
        || util::literal_block(&call).is_some()
        || (fold && util::signed_numeric(&call).is_some())
    {
        return None;
    }
    Some(call)
}

/// The value of a Parser `int` node (`1`, `-1`, `- 1`, and `__LINE__`,
/// whose value is its line), when it fits.
fn int_value(source: &SourceFile, node: &Node<'_>, fold: bool) -> Option<i128> {
    if node.as_source_line_node().is_some() {
        let line = source
            .line_index()
            .line_of(node.location().start() as usize);
        return Some(line as i128 + 1);
    }
    let (int, negate) = match node.as_call_node() {
        Some(call) if fold => {
            let lit = util::signed_numeric(&call)?;
            (lit.as_integer_node()?, call.name().as_slice() == b"-@")
        }
        _ => (node.as_integer_node()?, false),
    };
    let value = int.value();
    let (neg, digits) = value.to_u32_digits();
    if digits.len() > 3 {
        return None;
    }
    let mut v: i128 = 0;
    for &d in digits.iter().rev() {
        v = (v << 32) | i128::from(d);
    }
    Some(if neg != negate { -v } else { v })
}

/// `line_with_offset?(node, sign, num)`.
fn line_with_offset(
    source: &SourceFile,
    node: &Node<'_>,
    sign: &[u8],
    num: i128,
    fold: bool,
) -> bool {
    let Some(call) = as_send(node, fold) else {
        return false;
    };
    if call.name().as_slice() != sign || call.block().is_some() {
        return false;
    }
    let (Some(recv), Some(args)) = (call.receiver(), call.arguments()) else {
        return false;
    };
    let args: Vec<Node<'_>> = args.arguments().iter().collect();
    if args.len() != 1 {
        return false;
    }
    (is_line_keyword(&recv) && int_value(source, &args[0], fold) == Some(num))
        || (int_value(source, &recv, fold) == Some(num) && is_line_keyword(&args[0]))
}

/// `heredoc?`: an opening `<<...`.
fn heredoc_body_start(node: &Node<'_>) -> Option<usize> {
    let opens =
        |o: Option<ruby_prism::Location<'_>>| o.is_some_and(|o| o.as_slice().starts_with(b"<<"));
    if let Some(s) = node.as_string_node() {
        return opens(s.opening_loc()).then(|| s.content_loc().start() as usize);
    }
    if let Some(d) = node.as_interpolated_string_node() {
        if !opens(d.opening_loc()) {
            return None;
        }
        return Some(
            d.parts()
                .iter()
                .next()
                .map_or(d.closing_loc()?.start(), |p| p.location().start()) as usize,
        );
    }
    None
}

fn range(node: &Node<'_>) -> (usize, usize) {
    let l = node.location();
    (l.start() as usize, l.end() as usize)
}

/// `expected_line(sign, line_diff)`.
fn expected_line(sign: &str, line_diff: i64) -> String {
    if line_diff == 0 {
        "__LINE__".to_string()
    } else {
        format!("__LINE__ {sign} {}", line_diff.abs())
    }
}

impl Checker<'_> {
    fn line_of(&self, byte: usize) -> i64 {
        self.source.line_index().line_of(byte) as i64
    }

    /// `string_first_line(str_node)`.
    fn string_first_line(&self, code: &Node<'_>) -> i64 {
        match heredoc_body_start(code) {
            Some(start) => self.line_of(start),
            None => self.line_of(code.location().start() as usize),
        }
    }

    /// `line_difference(line_node, code)`.
    fn line_difference(&self, line_node: &Node<'_>, code: &Node<'_>) -> i64 {
        self.string_first_line(code) - self.line_of(line_node.location().start() as usize)
    }

    fn push(&mut self, offense: Offense) {
        // `current_offense_locations`: one offense per range.
        if self
            .offenses
            .iter()
            .any(|o| o.begin == offense.begin && o.end == offense.end)
        {
            return;
        }
        self.offenses.push(offense);
    }

    /// Adds the offense for `node`, whose message `format` built with
    /// `quote`.
    fn replace_offense(
        &mut self,
        message: String,
        quote: &Quote,
        node: &Node<'_>,
        replacement: &str,
    ) {
        let (b, e) = range(node);
        self.push(
            util::offense(
                COP_NAME,
                Severity::Convention,
                message,
                b,
                e,
                Some(vec![Edit {
                    begin: b,
                    end: e,
                    replacement: replacement.as_bytes().to_vec(),
                    replacement_json: None,
                }]),
            )
            .with_message_state(quote.state(State::FORMATTED_BINARY)),
        );
    }

    fn on_send(&mut self, node: &CallNode<'_>) {
        let name = node.name();
        let name = name.as_slice();
        if node.is_safe_navigation()
            || !matches!(
                name,
                b"eval" | b"class_eval" | b"module_eval" | b"instance_eval"
            )
        {
            return;
        }
        let is_eval = name == b"eval";
        if is_eval
            && node
                .receiver()
                .is_some_and(|r| !util::is_global_const(&r, &[b"Kernel"]))
        {
            return;
        }
        let args = util::parser_args(node.arguments(), node.block());
        let Some(code) = args.first() else {
            return;
        };
        if !is_str_or_dstr(code) {
            return;
        }
        let method_name = String::from_utf8_lossy(name).into_owned();
        self.check_location(node, &method_name, is_eval, &args, code);
    }

    fn check_location(
        &mut self,
        node: &CallNode<'_>,
        method_name: &str,
        is_eval: bool,
        args: &[Node<'_>],
        code: &Node<'_>,
    ) {
        let base = if is_eval { 2 } else { 1 };
        let file = args.get(base);
        let line = args.get(base + 1);
        let last = args.last().expect("code is an argument");
        if line.is_some() {
            self.check_file(method_name, file.expect("file before line"));
            self.check_line(method_name, last, code);
        } else if let Some(file) = file {
            self.check_file(method_name, file);
            let line_str = self.missing_line(last, code);
            self.register_offense(node, method_name, is_eval, Some((last, line_str)));
        } else if is_eval && args.len() < 2 {
            self.register_offense(node, method_name, is_eval, None);
        } else {
            let line_str = format!("__FILE__, {}", self.missing_line(last, code));
            self.register_offense(node, method_name, is_eval, Some((last, line_str)));
        }
    }

    /// `register_offense`, with the `insert_after` correction's text.
    fn register_offense(
        &mut self,
        node: &CallNode<'_>,
        method_name: &str,
        is_eval: bool,
        insert: Option<(&Node<'_>, String)>,
    ) {
        let message = if is_eval {
            MSG_EVAL.to_string()
        } else {
            format!("Pass `__FILE__` and `__LINE__` to `{method_name}`.")
        };
        let (b, e) = util::send_range(node);
        let corrector = insert.map(|(last, text)| {
            let at = last.location().end() as usize;
            let mut c = Corrector::new(self.source.raw.len());
            c.insert_after(at, at, format!(", {text}"))
                .expect("insertion inside the source");
            c
        });
        self.push(Offense {
            cop_name: COP_NAME.to_string(),
            severity: Severity::Convention,
            message,
            begin: b,
            end: e,
            correctable: corrector.is_some(),
            corrector,
            ..Default::default()
        });
    }

    fn check_file(&mut self, method_name: &str, file_node: &Node<'_>) {
        if is_file_keyword(file_node) {
            return;
        }
        let (b, e) = range(file_node);
        let quote = self.source.quote(b, e);
        let message = format!(
            "Incorrect file for `{method_name}`; use `__FILE__` instead of `{}`.",
            quote.text
        );
        self.replace_offense(message, &quote, file_node, "__FILE__");
    }

    fn check_line(&mut self, method_name: &str, line_node: &Node<'_>, code: &Node<'_>) {
        if is_variable(line_node) {
            return;
        }
        if let Some(call) = as_send(line_node, self.fold)
            && call.name().as_slice() != b"+"
        {
            return;
        }
        let line_diff = self.line_difference(line_node, code);
        if line_diff == 0 {
            if is_line_keyword(line_node) {
                return;
            }
            self.add_offense_for_incorrect_line(method_name, line_node, "", 0);
        } else {
            let sign = if line_diff > 0 { "+" } else { "-" };
            if line_with_offset(
                self.source,
                line_node,
                sign.as_bytes(),
                i128::from(line_diff.abs()),
                self.fold,
            ) {
                return;
            }
            self.add_offense_for_incorrect_line(method_name, line_node, sign, line_diff);
        }
    }

    fn add_offense_for_incorrect_line(
        &mut self,
        method_name: &str,
        line_node: &Node<'_>,
        sign: &str,
        line_diff: i64,
    ) {
        let expected = expected_line(sign, line_diff);
        let (b, e) = range(line_node);
        let quote = self.source.quote(b, e);
        let message = format!(
            "Incorrect line number for `{method_name}`; use `{expected}` instead of `{}`.",
            quote.text
        );
        self.replace_offense(message, &quote, line_node, &expected);
    }

    /// `missing_line(node, code)`.
    fn missing_line(&self, last: &Node<'_>, code: &Node<'_>) -> String {
        let line_diff = self.line_difference(last, code);
        let sign = if line_diff > 0 { "+" } else { "-" };
        expected_line(sign, line_diff)
    }
}
