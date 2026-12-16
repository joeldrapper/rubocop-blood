//! `Style/FormatString`, matched on Prism's AST.
//!
//! Upstream (rubocop 1.92.3) defines only `on_send` (no `on_csend`), so a
//! `&.` call is never checked. `formatter` matches a Parser `send`:
//!
//! * `(send nil? {:sprintf :format} _ _ ...)`: a receiverless call with at
//!   least two Parser arguments (a `&blk` counts);
//! * `(send {str dstr} :% ...)`: `%` on a string literal (Prism's
//!   `StringNode`, `InterpolatedStringNode`, and `SourceFileNode`, which
//!   rubocop-ast builds as `str`), with any arguments, none included;
//! * `(send !nil? :% {array hash})`: `%` with exactly one argument, an array
//!   or a hash (Parser builds bare keyword arguments as `hash` too).
//!
//! The offense is the selector (`message_loc`); a call with a literal block
//! is a Parser `block` around the `send`, which is still checked, and the
//! `send`'s range ([`send_range`]) leaves the block out.
//!
//! Corrections only `replace`, so they are plain edits. The corrector block
//! runs whenever the offense's lines are enabled (with or without
//! autocorrect) and records every node it handles past the
//! `variable_argument?` check in `corrected_ranges`; a later (nested) node
//! inside a recorded range gets an offense with no correction. The visit is
//! pre-order, as upstream's `Commissioner` walk, so ancestors are recorded
//! first.
//!
//! Upstream quirks reproduced:
//!
//! * `'%s'.%()` (no argument) under `format`/`sprintf` raises
//!   `NoMethodError` (`nil.type`) in the corrector block: a cop error at the
//!   `send`, and no offense (the exception leaves `add_offense` before the
//!   offense is recorded); on a disabled line the block does not run and
//!   the offense is reported.
//! * `format(f, a[1])` corrects to `f % (a[1])`: `[]`/`[]=` are operator
//!   methods and an index call has no `)` end; a setter call
//!   (`format(f, a.b = 1)`, `a&.b = 1`) is parenthesized because a send's
//!   `assignment?` is `setter_method?`.
//! * Anonymous `*`/`**`/`&` arguments are `forwarded_restarg`,
//!   `forwarded_kwrestarg` and `(block_pass nil)` in Parser, so they are
//!   copied as they are (`f % *`, `f % { ** }`, `f % &`).
//! * `- 1` is an `int` literal under `parser_whitequark` (no parentheses,
//!   autocorrectable) and a `-@` send under `parser_prism`.
//! * The format argument is copied unparenthesized (`format(a ? b : c, x)`
//!   becomes `a ? b : c % x`), and arguments after a `%` call's first are
//!   dropped (`'a'.%(1, 2)` becomes `format('a', 1)`).

use super::util::{column, line0, operator_method, parser_args, send_range, signed_numeric};
use crate::offense::{Edit, Offense, Severity};
use ruby_prism::{CallNode, Node, Visit};

pub const COP_NAME: &str = "Style/FormatString";

/// This cop's entry ([`super::Cop`]).
pub const COP: super::Cop = super::Cop {
    status: super::Status::Verified,
    native: Some(&FormatString),
    notes: "verified 0 diffs: copdiff on spec corpus, 5 src + 5 default repos (default config), \
            and EnforcedStyle format/sprintf/percent on default repos + spec corpus + edge dir \
            under Ruby 2.7, 3.4 and 3.3 with parser_prism (and Preview: true); -a/-A trees \
            identical per style on the edge dir (CRLF, iso-8859-1, multibyte, heredocs, \
            multiline/parenthesized args, splats, anonymous forwarding, blocks, csend, \
            Kernel.format, disable comments, nested calls), spec corpus and corpus files; \
            reproduces the `'%s'.%()` NoMethodError and the broken percent correction of \
            calls with a block or block-pass",
};

/// The native-cop hook ([`super::NativeCop`]).
pub struct FormatString;

#[derive(Clone, Copy, PartialEq, Eq, Debug)]
enum Style {
    Format,
    Sprintf,
    Percent,
}

impl Style {
    /// `method_name(style)`, as the message prints it.
    fn method_name(self) -> &'static str {
        match self {
            Style::Format => "format",
            Style::Sprintf => "sprintf",
            Style::Percent => "String#%",
        }
    }

    /// `style.to_s`, as corrections spell it.
    fn as_str(self) -> &'static str {
        match self {
            Style::Format => "format",
            Style::Sprintf => "sprintf",
            Style::Percent => "percent",
        }
    }
}

struct Configured {
    style: Style,
    fold_signed: bool,
}

impl super::NativeCop for FormatString {
    fn name(&self) -> &'static str {
        COP_NAME
    }

    fn native_autocorrect(&self) -> bool {
        true
    }

    fn configure(
        &self,
        cop_config: &crate::config::CopConfig,
        config: &crate::config::Config,
    ) -> Result<Box<dyn super::ConfiguredCop>, String> {
        let style = match cop_config.str("EnforcedStyle") {
            Some("format") => Style::Format,
            Some("sprintf") => Style::Sprintf,
            Some("percent") => Style::Percent,
            other => return Err(format!("EnforcedStyle: {other:?}")),
        };
        Ok(Box::new(Configured {
            style,
            fold_signed: config.parser_engine() == "parser_whitequark",
        }))
    }
}

impl super::ConfiguredCop for Configured {
    fn investigate(&self, file: &super::FileContext<'_>) -> Vec<Offense> {
        let mut v = Checker {
            file,
            style: self.style,
            fold_signed: self.fold_signed,
            corrected_ranges: vec![],
            offenses: vec![],
        };
        v.visit(&file.parse.node());
        v.offenses
    }
}

struct Checker<'a, 'f> {
    file: &'a super::FileContext<'f>,
    style: Style,
    fold_signed: bool,
    corrected_ranges: Vec<(usize, usize)>,
    offenses: Vec<Offense>,
}

/// A Parser `str` or `dstr`.
fn is_str_or_dstr(node: &Node<'_>) -> bool {
    node.as_string_node().is_some()
        || node.as_interpolated_string_node().is_some()
        || node.as_source_file_node().is_some()
}

fn range(node: &Node<'_>) -> (usize, usize) {
    let loc = node.location();
    (loc.start() as usize, loc.end() as usize)
}

/// rubocop-ast's `assignment?`: `EQUALS_ASSIGNMENTS` and
/// `SHORTHAND_ASSIGNMENTS`, and on a `send`/`csend` `setter_method?` (it
/// has an `=` operator: `a.b = 1`, `a&.b = 1`, `a[1] = 2`).
fn is_assignment(node: &Node<'_>) -> bool {
    if let Some(c) = node.as_call_node() {
        return c.equal_loc().is_some();
    }
    matches!(
        node,
        Node::LocalVariableWriteNode { .. }
            | Node::InstanceVariableWriteNode { .. }
            | Node::ClassVariableWriteNode { .. }
            | Node::GlobalVariableWriteNode { .. }
            | Node::ConstantWriteNode { .. }
            | Node::ConstantPathWriteNode { .. }
            | Node::MultiWriteNode { .. }
            | Node::LocalVariableOperatorWriteNode { .. }
            | Node::LocalVariableOrWriteNode { .. }
            | Node::LocalVariableAndWriteNode { .. }
            | Node::InstanceVariableOperatorWriteNode { .. }
            | Node::InstanceVariableOrWriteNode { .. }
            | Node::InstanceVariableAndWriteNode { .. }
            | Node::ClassVariableOperatorWriteNode { .. }
            | Node::ClassVariableOrWriteNode { .. }
            | Node::ClassVariableAndWriteNode { .. }
            | Node::GlobalVariableOperatorWriteNode { .. }
            | Node::GlobalVariableOrWriteNode { .. }
            | Node::GlobalVariableAndWriteNode { .. }
            | Node::ConstantOperatorWriteNode { .. }
            | Node::ConstantOrWriteNode { .. }
            | Node::ConstantAndWriteNode { .. }
            | Node::ConstantPathOperatorWriteNode { .. }
            | Node::ConstantPathOrWriteNode { .. }
            | Node::ConstantPathAndWriteNode { .. }
            | Node::CallOperatorWriteNode { .. }
            | Node::CallOrWriteNode { .. }
            | Node::CallAndWriteNode { .. }
            | Node::IndexOperatorWriteNode { .. }
            | Node::IndexOrWriteNode { .. }
            | Node::IndexAndWriteNode { .. }
    )
}

/// A Prism call that is a Parser `send` (not `&.`, no literal block).
fn as_send<'pr>(node: &Node<'pr>) -> Option<CallNode<'pr>> {
    node.as_call_node().filter(|c| {
        !c.is_safe_navigation() && !c.block().is_some_and(|b| b.as_block_node().is_some())
    })
}

/// A Prism call that is a Parser `send` or `csend` (no literal block).
fn as_call_type<'pr>(node: &Node<'pr>) -> Option<CallNode<'pr>> {
    node.as_call_node()
        .filter(|c| !c.block().is_some_and(|b| b.as_block_node().is_some()))
}

const AUTOCORRECTABLE_METHODS: &[&[u8]] = &[
    b"to_d", b"to_f", b"to_h", b"to_i", b"to_r", b"to_s", b"to_sym",
];

impl Checker<'_, '_> {
    fn text(&self, (b, e): (usize, usize)) -> String {
        self.file.source.text(b, e).into_owned()
    }

    /// `- 1` folded into an `int` literal (parser_whitequark).
    fn signed_literal(&self, node: &Node<'_>) -> bool {
        self.fold_signed
            && node
                .as_call_node()
                .is_some_and(|c| signed_numeric(&c).is_some())
    }

    /// rubocop-ast's `literal?`.
    fn is_literal(&self, node: &Node<'_>) -> bool {
        matches!(
            node,
            Node::StringNode { .. }
                | Node::InterpolatedStringNode { .. }
                | Node::SourceFileNode { .. }
                | Node::XStringNode { .. }
                | Node::InterpolatedXStringNode { .. }
                | Node::IntegerNode { .. }
                | Node::SourceLineNode { .. }
                | Node::FloatNode { .. }
                | Node::SymbolNode { .. }
                | Node::InterpolatedSymbolNode { .. }
                | Node::ArrayNode { .. }
                | Node::HashNode { .. }
                | Node::KeywordHashNode { .. }
                | Node::RegularExpressionNode { .. }
                | Node::InterpolatedRegularExpressionNode { .. }
                | Node::TrueNode { .. }
                | Node::FalseNode { .. }
                | Node::NilNode { .. }
                | Node::RangeNode { .. }
                | Node::ImaginaryNode { .. }
                | Node::RationalNode { .. }
        ) || self.signed_literal(node)
    }

    /// `autocorrectable?`: a literal, or a known conversion call.
    fn autocorrectable(&self, node: &Node<'_>) -> bool {
        if self.is_literal(node) {
            return true;
        }
        as_call_type(node).is_some_and(|c| AUTOCORRECTABLE_METHODS.contains(&c.name().as_slice()))
    }

    /// `formatter(node)`: the detected style.
    fn formatter(&self, call: &CallNode<'_>, args: &[Node<'_>]) -> Option<Style> {
        if call.is_safe_navigation() {
            return None;
        }
        match (call.receiver(), call.name().as_slice()) {
            (None, b"format") if args.len() >= 2 => Some(Style::Format),
            (None, b"sprintf") if args.len() >= 2 => Some(Style::Sprintf),
            (Some(recv), b"%") => {
                let hit = is_str_or_dstr(&recv)
                    || (args.len() == 1
                        && matches!(
                            args[0],
                            Node::ArrayNode { .. }
                                | Node::HashNode { .. }
                                | Node::KeywordHashNode { .. }
                        ));
                hit.then_some(Style::Percent)
            }
            _ => None,
        }
    }

    /// `on_send`.
    fn on_send(&mut self, call: &CallNode<'_>) {
        let args = parser_args(call.arguments(), call.block());
        let Some(detected) = self.formatter(call, &args) else {
            return;
        };
        if detected == self.style {
            return;
        }
        let Some(sel) = call.message_loc() else {
            return;
        };
        let (begin, end) = (sel.start() as usize, sel.end() as usize);
        let message = format!(
            "Favor `{}` over `{}`.",
            self.style.method_name(),
            detected.method_name()
        );
        let edits = if self.file.enabled_lines(COP_NAME, begin, end) {
            match self.autocorrect(call, &args) {
                Ok(edits) => edits,
                Err(()) => return,
            }
        } else {
            None
        };
        self.offenses.push(Offense {
            cop_name: COP_NAME.to_string(),
            severity: Severity::Convention,
            message,
            begin,
            end,
            correctable: edits.is_some(),
            edits: edits.unwrap_or_default(),
            ..Offense::default()
        });
    }

    /// `autocorrect`: `Ok(None)` when the corrector stays empty, `Err` when
    /// upstream raised (the error is recorded).
    fn autocorrect(
        &mut self,
        call: &CallNode<'_>,
        args: &[Node<'_>],
    ) -> Result<Option<Vec<Edit>>, ()> {
        let name = call.name().as_slice();
        let recv = call.receiver();
        // `variable_argument?`
        if name == b"%"
            && recv.as_ref().is_some_and(is_str_or_dstr)
            && args.len() == 1
            && !self.autocorrectable(&args[0])
        {
            return Ok(None);
        }
        let node = send_range(call);
        if self
            .corrected_ranges
            .iter()
            .any(|&(b, e)| b <= node.0 && node.1 <= e)
        {
            return Ok(None);
        }
        self.corrected_ranges.push(node);

        if name == b"%" {
            return self.autocorrect_from_percent(call, node, args).map(Some);
        }
        Ok(Some(match self.style {
            Style::Percent => self.autocorrect_to_percent(node, args),
            Style::Format | Style::Sprintf => {
                let sel = call.message_loc().expect("format call has a selector");
                Edit {
                    begin: sel.start() as usize,
                    end: sel.end() as usize,
                    replacement: self.style.as_str().as_bytes().to_vec(),
                    replacement_json: None,
                }
            }
        })
        .map(|e| vec![e]))
    }

    fn autocorrect_from_percent(
        &self,
        call: &CallNode<'_>,
        node: (usize, usize),
        args: &[Node<'_>],
    ) -> Result<Vec<Edit>, ()> {
        let Some(rhs) = args.first() else {
            // `percent_rhs.type` on nil.
            let src = self.file.source;
            self.file.cop_error(super::CopError {
                cop: COP_NAME,
                line: Some(line0(src, node.0) as u64 + 1),
                column: Some(column(src, node.0) as u64),
                class: "NoMethodError".into(),
                message: "undefined method `type' for nil".into(),
            });
            return Err(());
        };
        let children: Option<Vec<Node<'_>>> = if let Some(a) = rhs.as_array_node() {
            Some(a.elements().iter().collect())
        } else if let Some(h) = rhs.as_hash_node() {
            Some(h.elements().iter().collect())
        } else {
            rhs.as_keyword_hash_node()
                .map(|h| h.elements().iter().collect())
        };
        let rhs_src = match children {
            Some(children) => children
                .iter()
                .map(|c| self.text(range(c)))
                .collect::<Vec<_>>()
                .join(", "),
            None => self.text(range(rhs)),
        };
        let recv = call.receiver().expect("`%` call has a receiver");
        let corrected = format!(
            "{}({}, {})",
            self.style.as_str(),
            self.text(range(&recv)),
            rhs_src
        );
        Ok(vec![Edit {
            begin: node.0,
            end: node.1,
            replacement: corrected.into_bytes(),
            replacement_json: None,
        }])
    }

    fn autocorrect_to_percent(&self, node: (usize, usize), args: &[Node<'_>]) -> Edit {
        let format = self.text(range(&args[0]));
        let params = &args[1..];
        let rhs = if params.len() == 1 {
            self.format_single_parameter(&params[0])
        } else {
            format!(
                "[{}]",
                params
                    .iter()
                    .map(|p| self.text(range(p)))
                    .collect::<Vec<_>>()
                    .join(", ")
            )
        };
        Edit {
            begin: node.0,
            end: node.1,
            replacement: format!("{format} % {rhs}").into_bytes(),
            replacement_json: None,
        }
    }

    fn format_single_parameter(&self, arg: &Node<'_>) -> String {
        // An anonymous `*` is Parser's `forwarded_restarg`, not a `splat`.
        if let Some(splat) = arg.as_splat_node()
            && let Some(inner) = splat.expression()
        {
            return self.format_splatted_parameter(&inner);
        }
        let source = self.text(range(arg));
        if arg.as_keyword_hash_node().is_some() {
            return format!("{{ {source} }}");
        }
        if self.requires_parentheses(arg) {
            format!("({source})")
        } else {
            source
        }
    }

    fn format_splatted_parameter(&self, arg: &Node<'_>) -> String {
        if arg.as_hash_node().is_some() || arg.as_keyword_hash_node().is_some() {
            return format!("{}.to_a", self.text(range(arg)));
        }
        self.format_single_parameter(arg)
    }

    /// `requires_parentheses?`.
    fn requires_parentheses(&self, arg: &Node<'_>) -> bool {
        if is_assignment(arg)
            || matches!(
                arg,
                Node::IfNode { .. }
                    | Node::UnlessNode { .. }
                    | Node::AndNode { .. }
                    | Node::OrNode { .. }
                    | Node::RangeNode { .. }
            )
        {
            return true;
        }
        if self.signed_literal(arg) {
            return false;
        }
        as_send(arg).is_some_and(|c| {
            operator_method(c.name().as_slice())
                && !c.closing_loc().is_some_and(|l| l.as_slice() == b")")
        })
    }
}

impl<'pr> Visit<'pr> for Checker<'_, '_> {
    fn visit_call_node(&mut self, node: &CallNode<'pr>) {
        self.on_send(node);
        ruby_prism::visit_call_node(self, node);
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::config::{ConfigOptions, ConfigStore};
    use crate::cops::{FileContext, NativeCop};
    use crate::source::SourceFile;
    use std::sync::atomic::{AtomicUsize, Ordering};

    static N: AtomicUsize = AtomicUsize::new(0);

    /// (offense text, replacement) per offense, and the number of cop errors.
    fn run(style: &str, ruby: &str, src: &str) -> (Vec<(String, Option<String>)>, usize) {
        let dir = std::env::temp_dir().join(format!(
            "rubocop-native-format-string-{}-{}",
            std::process::id(),
            N.fetch_add(1, Ordering::SeqCst)
        ));
        std::fs::create_dir_all(&dir).unwrap();
        std::fs::write(
            dir.join(".rubocop.yml"),
            format!(
                "AllCops:\n  TargetRubyVersion: {ruby}\nStyle/FormatString:\n  EnforcedStyle: {style}\n"
            ),
        )
        .unwrap();
        let mut opts = ConfigOptions::new(dir.clone());
        opts.home = None;
        opts.xdg_config_home = None;
        let store = ConfigStore::new(opts).unwrap();
        let config = store.for_dir(&dir).unwrap();
        let cop_config = config.for_badge_owned(COP_NAME);
        let cop = FormatString.configure(&cop_config, &config).unwrap();
        let path = dir.join("t.rb");
        let source = SourceFile::from_bytes(path.clone(), src.as_bytes().to_vec());
        let parse = ruby_prism::parse(&source.raw);
        let file = FileContext::new(&path, &source, &parse, &config);
        let mut offenses = cop.investigate(&file);
        offenses.sort_by_key(|o| o.begin);
        let _ = std::fs::remove_dir_all(&dir);
        let out = offenses
            .iter()
            .map(|o| {
                let fix = o
                    .correctable
                    .then(|| o.edits[0].replacement_str().into_owned());
                (src[o.begin..o.end].to_string(), fix)
            })
            .collect();
        (out, file.errors.borrow().len())
    }

    fn one(style: &str, src: &str) -> Option<String> {
        let (offs, errors) = run(style, "3.4", src);
        assert_eq!((offs.len(), errors), (1, 0), "{src}");
        offs[0].1.clone()
    }

    #[test]
    fn format_style() {
        assert_eq!(one("format", "sprintf('%s', 1)").as_deref(), Some("format"));
        assert_eq!(
            one("format", "x % [1, 2]").as_deref(),
            Some("format(x, 1, 2)")
        );
        assert_eq!(
            one("format", "'%{a}' % { a: 1 }").as_deref(),
            Some("format('%{a}', a: 1)")
        );
        assert_eq!(one("format", "'%s' % y"), None);
        assert_eq!(
            one("format", "'%s' % y&.to_s").as_deref(),
            Some("format('%s', y&.to_s)")
        );
        assert!(
            run("format", "3.4", "x&.%([1]); x % y; format('%s')")
                .0
                .is_empty()
        );
    }

    #[test]
    fn sprintf_style() {
        assert_eq!(
            one("sprintf", "format('%s', 1)").as_deref(),
            Some("sprintf")
        );
        assert_eq!(
            one("sprintf", "\"%s\" % [1, 2]").as_deref(),
            Some("sprintf(\"%s\", 1, 2)")
        );
    }

    #[test]
    fn percent_style() {
        assert_eq!(
            one("percent", "format('%s', a, b)").as_deref(),
            Some("'%s' % [a, b]")
        );
        assert_eq!(
            one("percent", "format('%s', a: 1)").as_deref(),
            Some("'%s' % { a: 1 }")
        );
        assert_eq!(
            one("percent", "format('%s', *{ a: 1 })").as_deref(),
            Some("'%s' % { a: 1 }.to_a")
        );
        assert_eq!(
            one("percent", "format('%s', *a)").as_deref(),
            Some("'%s' % a")
        );
        for (arg, want) in [
            ("a ? b : c", "(a ? b : c)"),
            ("a + b", "(a + b)"),
            ("a.+(b)", "a.+(b)"),
            ("a[1]", "(a[1])"),
            ("a.b = 1", "(a.b = 1)"),
            ("x = 1", "(x = 1)"),
            ("1..2", "(1..2)"),
            ("- 1", "(- 1)"),
        ] {
            let src = format!("format('%s', {arg})");
            assert_eq!(one("percent", &src).unwrap(), format!("'%s' % {want}"));
        }
        // parser_whitequark folds `- 1` into an `int` literal.
        let (offs, _) = run("percent", "3.2", "format('%s', - 1)");
        assert_eq!(offs[0].1.as_deref(), Some("'%s' % - 1"));
    }

    #[test]
    fn nested_and_errors() {
        let (offs, _) = run("percent", "3.4", "format('%s', format('%s', 1))");
        assert_eq!(offs.len(), 2);
        assert!(offs[0].1.is_some() && offs[1].1.is_none());
        // `nil.type`: a cop error and no offense.
        assert_eq!(run("format", "3.4", "'%s'.%()"), (vec![], 1));
    }
}
