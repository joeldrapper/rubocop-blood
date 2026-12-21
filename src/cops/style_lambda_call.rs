//! `Style/LambdaCall`, matched directly on Prism's AST.
//!
//! Upstream (rubocop 1.92.3) checks every `send`/`csend` of `call` with a
//! receiver (`RESTRICT_ON_SEND = %i[call]`), skipping one whose source range
//! holds a comment or whose arguments hold a heredoc (`any_str` anywhere
//! below an argument). With `EnforcedStyle: call` it flags the implicit form
//! (`a.(x)`, no selector), with `braces` the explicit one (`a.call(x)`); the
//! correction replaces the send with `receiver + dot + call(args)` or
//! `receiver + dot + (args)`.
//!
//! Parser node shapes this relies on:
//!
//! * The `send` is a Prism `CallNode` named `call` (its range without a
//!   literal block, with a block-pass argument: [`send_range`]), or the
//!   read half of `a.call += 1` / `||=` / `&&=` (`Call*WriteNode` with
//!   `read_name` `call`): Parser's `op_asgn`/`or_asgn`/`and_asgn` hold a
//!   `send` from the receiver to the selector. Its selector is
//!   `message_loc`, its dot `call_operator_loc` (`.`, `&.` or `::`).
//! * Arguments are Prism's arguments plus a `BlockArgumentNode` (Parser's
//!   `block_pass`). Heredocs are `StringNode`/`XStringNode` and their
//!   interpolated forms whose opening starts with `<<`.
//! * The corrector block calls `part_of_ignored_node?` and `ignore_node`, so
//!   a send inside a corrected send (by Parser range) is reported without a
//!   correction. The block only runs when the offense's first line is
//!   enabled (`add_offense` checks `enabled_line?`), and Parser visits outer
//!   sends first, as this walk does.
//! * Upstream's braces-style message for a send without arguments reads a
//!   local that is `nil` there, so `a.call` prefers `a.()`; an op-assign
//!   (`a.call += 1`) is corrected to `a.() += 1`, which does not parse.

use super::nodes::Kind;
use crate::offense::{Edit, Offense, Severity};
use ruby_prism::{CallNode, Location, Node, Visit};

pub const COP_NAME: &str = "Style/LambdaCall";

pub const COP: super::Cop = super::Cop {
    native: Some(&LambdaCall),
    status: super::Status::Verified,
    notes: "0 diffs vs 1.92.3: copdiff specs+default+src (152), braces on default (4992), difftest default/specs (68), -a/-A default, braces -a/-A default, mini spec corpus; edge file (heredocs, comments, CRLF, iso-8859-1, op-asgn, &., ::, numblock/itblock, nested) under call/braces x 2.7/3.4 x whitequark/prism and Safe/SafeAutoCorrect/AutoCorrect variants",
};

/// The native-cop hook ([`super::NativeCop`]).
pub struct LambdaCall;

#[derive(Clone, Copy, PartialEq, Eq)]
enum Style {
    /// `EnforcedStyle: call` (`explicit_style?`).
    Call,
    /// `EnforcedStyle: braces` (`implicit_style?`).
    Braces,
}

struct Configured {
    style: Style,
    safe: bool,
}

impl super::NativeCop for LambdaCall {
    fn name(&self) -> &'static str {
        COP_NAME
    }

    fn configure(
        &self,
        cop_config: &crate::config::CopConfig,
        _config: &crate::config::Config,
    ) -> Result<Box<dyn super::ConfiguredCop>, String> {
        // `ConfigurableEnforcedStyle#style` raises for a style outside
        // `SupportedStyles`; leave anything unexpected to the bridge.
        let supported = cop_config.strings("SupportedStyles");
        let style = match cop_config.str("EnforcedStyle") {
            Some("call") => Style::Call,
            Some("braces") => Style::Braces,
            other => return Err(format!("unsupported EnforcedStyle {other:?}")),
        };
        let name = if style == Style::Call {
            "call"
        } else {
            "braces"
        };
        if !supported.iter().any(|s| s == name) {
            return Err(format!("EnforcedStyle {name} not in SupportedStyles"));
        }
        let fetch = |k: &str| cop_config.get(k).is_none_or(|v| v.truthy());
        Ok(Box::new(Configured {
            style,
            safe: fetch("Safe") && fetch("SafeAutoCorrect"),
        }))
    }

    fn native_autocorrect(&self) -> bool {
        true
    }
}

impl super::ConfiguredCop for Configured {
    fn investigate(&self, file: &super::FileContext<'_>) -> Vec<Offense> {
        let comments: Vec<(usize, usize)> = file
            .parse
            .comments()
            .map(|c| {
                let l = c.location();
                (l.start() as usize, l.end() as usize)
            })
            .collect();
        let mut finder = Finder {
            cfg: self,
            file,
            comments,
            ignored: vec![],
            offenses: vec![],
        };
        let nodes = file.nodes();
        for id in nodes.ids_of_any(&[
            Kind::CallNode,
            Kind::CallOperatorWriteNode,
            Kind::CallOrWriteNode,
            Kind::CallAndWriteNode,
        ]) {
            let node = nodes.node(id);
            if let Some(n) = node.as_call_node() {
                finder.check_call(&n);
            } else if let Some(n) = node.as_call_operator_write_node() {
                finder.check_write(
                    n.read_name().as_slice(),
                    n.receiver(),
                    n.call_operator_loc(),
                    n.message_loc(),
                );
            } else if let Some(n) = node.as_call_or_write_node() {
                finder.check_write(
                    n.read_name().as_slice(),
                    n.receiver(),
                    n.call_operator_loc(),
                    n.message_loc(),
                );
            } else if let Some(n) = node.as_call_and_write_node() {
                finder.check_write(
                    n.read_name().as_slice(),
                    n.receiver(),
                    n.call_operator_loc(),
                    n.message_loc(),
                );
            }
        }
        finder.offenses
    }
}

/// One Parser `send` of `call`, as the cop sees it.
struct Send<'pr> {
    begin: usize,
    end: usize,
    receiver: Node<'pr>,
    dot: Option<Location<'pr>>,
    /// `loc.selector` is present (not `implicit_call?`).
    selector: bool,
    /// Parser's arguments (a block-pass included).
    args: Vec<Node<'pr>>,
}

struct Finder<'a, 'f> {
    cfg: &'a Configured,
    file: &'a super::FileContext<'f>,
    comments: Vec<(usize, usize)>,
    /// `ignored_nodes`: Parser ranges of corrected sends.
    ignored: Vec<(usize, usize)>,
    offenses: Vec<Offense>,
}

/// Byte range of the Parser `send` node for a call (see
/// `util::send_range`).
fn send_range(call: &CallNode<'_>) -> (usize, usize) {
    super::util::send_range(call)
}

/// Whether `node` or a node below it is a heredoc (`any_str` with a heredoc
/// location).
pub fn contains_heredoc(node: &Node<'_>) -> bool {
    struct V(bool);
    fn heredoc_open(open: Option<Location<'_>>) -> bool {
        open.is_some_and(|o| o.as_slice().starts_with(b"<<"))
    }
    impl<'pr> Visit<'pr> for V {
        fn visit_branch_node_enter(&mut self, node: Node<'pr>) {
            if self.0 {
                return;
            }
            let hd = if let Some(s) = node.as_interpolated_string_node() {
                heredoc_open(s.opening_loc())
            } else if let Some(s) = node.as_interpolated_x_string_node() {
                heredoc_open(Some(s.opening_loc()))
            } else {
                false
            };
            self.0 |= hd;
        }
        fn visit_leaf_node_enter(&mut self, node: Node<'pr>) {
            if self.0 {
                return;
            }
            let hd = if let Some(s) = node.as_string_node() {
                heredoc_open(s.opening_loc())
            } else if let Some(s) = node.as_x_string_node() {
                heredoc_open(Some(s.opening_loc()))
            } else {
                false
            };
            self.0 |= hd;
        }
    }
    let mut v = V(false);
    v.visit(node);
    v.0
}

impl<'pr> Finder<'_, '_> {
    fn text(&self, begin: usize, end: usize) -> String {
        self.file.source.text(begin, end).into_owned()
    }

    fn buffer(&self, begin: usize, end: usize, out: &mut Vec<u8>) {
        self.file.source.buffer_bytes(begin, end, out);
    }

    fn on_send(&mut self, send: Send<'pr>) {
        let (begin, end) = (send.begin, send.end);
        // comments_in_node?
        if self.comments.iter().any(|&(b, e)| begin <= b && e <= end) {
            return;
        }
        // heredoc_argument?
        if send.args.iter().any(contains_heredoc) {
            return;
        }
        // offense?
        let offense = match self.cfg.style {
            Style::Call => !send.selector,
            Style::Braces => send.selector,
        };
        if !offense {
            return;
        }
        // prefer
        let r = send.receiver.location();
        let (rb, re) = (r.start() as usize, r.end() as usize);
        let dot = send.dot.map(|d| (d.start() as usize, d.end() as usize));
        let arg_ranges: Vec<(usize, usize)> = send
            .args
            .iter()
            .map(|a| {
                let l = a.location();
                (l.start() as usize, l.end() as usize)
            })
            .collect();
        // Message text (`Range#source`) and replacement bytes (the buffer).
        let mut msg_prefer = self.text(rb, re);
        let mut repl = vec![];
        self.buffer(rb, re, &mut repl);
        if let Some((db, de)) = dot {
            msg_prefer.push_str(&self.text(db, de));
            self.buffer(db, de, &mut repl);
        }
        let mut args_text = String::new();
        let mut args_buf = vec![];
        for (i, &(ab, ae)) in arg_ranges.iter().enumerate() {
            if i > 0 {
                args_text.push_str(", ");
                args_buf.extend_from_slice(b", ");
            }
            args_text.push_str(&self.text(ab, ae));
            self.buffer(ab, ae, &mut args_buf);
        }
        match self.cfg.style {
            Style::Call => {
                msg_prefer.push_str("call");
                repl.extend_from_slice(b"call");
                if !arg_ranges.is_empty() {
                    msg_prefer.push_str(&format!("({args_text})"));
                    repl.push(b'(');
                    repl.extend_from_slice(&args_buf);
                    repl.push(b')');
                }
            }
            Style::Braces => {
                // `"(#{arguments})"`, `arguments` being nil without
                // arguments.
                msg_prefer.push_str(&format!("({args_text})"));
                repl.push(b'(');
                repl.extend_from_slice(&args_buf);
                repl.push(b')');
            }
        }
        let current = self.text(begin, end);
        let message = format!("Prefer the use of `{msg_prefer}` over `{current}`.");
        // `current_offense_locations`: `add_offense` returns before the
        // corrector block for a range already reported.
        if self
            .offenses
            .iter()
            .any(|o| o.begin == begin && o.end == end)
        {
            return;
        }
        // The corrector block runs only on an enabled line.
        let line0 = super::util::line0(self.file.source, begin);
        let mut edits = None;
        if self.file.enabled_line(COP_NAME, line0) {
            let ignored = self.ignored.iter().any(|&(b, e)| b <= begin && e >= end);
            if !ignored {
                edits = Some(vec![Edit {
                    begin,
                    end,
                    replacement: repl,
                    replacement_json: None,
                }]);
                self.ignored.push((begin, end));
            }
        }
        let mut o =
            super::util::offense(COP_NAME, Severity::Convention, message, begin, end, edits);
        o.correction_safe = self.cfg.safe;
        self.offenses.push(o);
    }

    fn check_call(&mut self, call: &CallNode<'pr>) {
        if call.name().as_slice() != b"call" {
            return;
        }
        let Some(receiver) = call.receiver() else {
            return;
        };
        let (begin, end) = send_range(call);
        let mut args: Vec<Node<'pr>> = call
            .arguments()
            .map(|a| a.arguments().iter().collect())
            .unwrap_or_default();
        if let Some(b) = call
            .block()
            .filter(|b| b.as_block_argument_node().is_some())
        {
            args.push(b);
        }
        self.on_send(Send {
            begin,
            end,
            receiver,
            dot: call.call_operator_loc(),
            selector: call.message_loc().is_some(),
            args,
        });
    }

    /// The `send` read by `a.call op= v` (Parser's `op_asgn`, `or_asgn`,
    /// `and_asgn`).
    fn check_write(
        &mut self,
        read_name: &[u8],
        receiver: Option<Node<'pr>>,
        dot: Option<Location<'pr>>,
        message: Option<Location<'pr>>,
    ) {
        if read_name != b"call" {
            return;
        }
        let Some(receiver) = receiver else {
            return;
        };
        let begin = receiver.location().start() as usize;
        let mut end = receiver.location().end() as usize;
        if let Some(d) = &dot {
            end = end.max(d.end() as usize);
        }
        if let Some(m) = &message {
            end = end.max(m.end() as usize);
        }
        self.on_send(Send {
            begin,
            end,
            receiver,
            dot,
            selector: message.is_some(),
            args: vec![],
        });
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

    /// (message, correctable) per offense, in source order.
    fn run(src: &str, style: &str) -> Vec<(String, bool)> {
        let dir = std::env::temp_dir().join(format!(
            "rubocop-native-lambda-call-{}-{}",
            std::process::id(),
            N.fetch_add(1, Ordering::SeqCst)
        ));
        std::fs::create_dir_all(&dir).unwrap();
        std::fs::write(
            dir.join(".rubocop.yml"),
            format!(
                "AllCops:\n  TargetRubyVersion: 3.4\nStyle/LambdaCall:\n  EnforcedStyle: {style}\n"
            ),
        )
        .unwrap();
        let mut opts = ConfigOptions::new(dir.clone());
        opts.home = None;
        opts.xdg_config_home = None;
        let store = ConfigStore::new(opts).unwrap();
        let config = store.for_dir(&dir).unwrap();
        let cop_config = config.for_badge_owned(COP_NAME);
        let cop = LambdaCall.configure(&cop_config, &config).unwrap();
        let path = dir.join("t.rb");
        let source = SourceFile::from_bytes(path.clone(), src.as_bytes().to_vec());
        let parse = ruby_prism::parse(&source.raw);
        let file = FileContext::new(&path, &source, &parse, &config);
        let mut offenses = cop.investigate(&file);
        offenses.sort_by_key(|o| o.begin);
        std::fs::remove_dir_all(&dir).ok();
        offenses
            .into_iter()
            .map(|o| (o.message, o.correctable))
            .collect()
    }

    fn msg(prefer: &str, current: &str) -> String {
        format!("Prefer the use of `{prefer}` over `{current}`.")
    }

    #[test]
    fn call_style() {
        assert_eq!(
            run("a.(b.(c), &d)\na&.()\na.call(1)\n", "call"),
            vec![
                (msg("a.call(b.(c), &d)", "a.(b.(c), &d)"), true),
                (msg("b.call(c)", "b.(c)"), false),
                (msg("a&.call", "a&.()"), true),
            ]
        );
    }

    #[test]
    fn braces_style() {
        assert_eq!(
            run("a.call\na::call x\na.call += 1\na.()\n", "braces"),
            vec![
                (msg("a.()", "a.call"), true),
                (msg("a::(x)", "a::call x"), true),
                (msg("a.()", "a.call"), true),
            ]
        );
    }

    #[test]
    fn comments_and_heredocs() {
        assert!(run("a.(1, # c\n  2)\na.(<<~X)\n  x\nX\n", "call").is_empty());
    }
}
