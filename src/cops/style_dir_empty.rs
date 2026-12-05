//! `Style/DirEmpty`, matched directly on Prism's AST.
//!
//! Upstream (rubocop 1.92.3) runs `on_send` only (no `on_csend`), with
//! `RESTRICT_ON_SEND = [:==, :!=, :>, :empty?, :none?]` and
//! `minimum_target_ruby_version 2.4` (applied by the runner), on a Parser
//! `send` that is not the send of a literal block (`block_literal?`), and
//! matches one of:
//!
//! * `(send (send (send $(const {nil? cbase} :Dir) :entries $_) :size)
//!   {:== :!= :>} (int 2))`;
//! * the same with `:children` and `(int 0)`;
//! * `(send (send $(const {nil? cbase} :Dir) :children $_) :empty?)`;
//! * `(send (send $(const {nil? cbase} :Dir) :each_child $_) :none?)`.
//!
//! The offense is the outer `send`; the message and the replacement are
//! `"#{bang}#{const.source}.empty?(#{arg.source})"`, `bang` being `!` for
//! `!=` and `>`, and the correction replaces the outer `send` with it.
//!
//! In Prism:
//!
//! * every `send` is a `CallNode` that is not safe navigation (every level
//!   of the pattern says `send`, so `Dir&.children(x).empty?` is left
//!   alone);
//! * Parser's arguments are the `ArgumentsNode`'s plus a `&blk`
//!   (`BlockArgumentNode` in `block`), so `$_` is exactly one of those, and
//!   `:size`/`:empty?`/`:none?` have none; a call with a literal block
//!   (`BlockNode`) is a `block` node in Parser and never matches as a
//!   receiver, and as the outer call it is `block_literal?`;
//! * `(const {nil? cbase} :Dir)` is a `ConstantReadNode` or a parentless
//!   `ConstantPathNode` (`::Dir`);
//! * `(int n)` is an `IntegerNode` (`0x2`, `+2`, `-0`), or a
//!   `SourceLineNode`: Parser reads `__LINE__` as `(int <line>)`, so
//!   `Dir.entries(x).size == __LINE__` on line 2 is an offense upstream
//!   too (reproduced, not a bug of the port). Under parser_whitequark a
//!   spaced sign folds into the literal (`+ 2`, `- 0` are `(int 2)`,
//!   `(int 0)`), where Prism has a `-@`/`+@` CallNode
//!   (`util::signed_numeric`).
//!
//! Sources in the message and the correction are Parser's buffer text
//! (UTF-8, CRLF-normalised).

use crate::cops::util;
use crate::offense::{Edit, Offense, Severity};
use crate::source::SourceFile;
use ruby_prism::{CallNode, Node, Visit};

pub const COP_NAME: &str = "Style/DirEmpty";

/// This cop's entry ([`super::Cop`]).
pub const COP: super::Cop = super::Cop {
    status: super::Status::Verified,
    native: Some(&DirEmpty),
    notes: "zero diffs: spec corpus, 5 repos (default + src), Enabled: true at TargetRubyVersion 2.7/3.4/2.3, ISO-8859-1/Shift_JIS LF/CRLF fixtures (-A byte-identical), autocorrect -a/-A on rails/mastodon/discourse and spec corpus",
};

/// The native-cop hook ([`super::NativeCop`]).
pub struct DirEmpty;

/// No parameters.
pub struct Config;

impl super::NativeCop for DirEmpty {
    fn name(&self) -> &'static str {
        COP_NAME
    }

    fn configure(
        &self,
        _cop_config: &crate::config::CopConfig,
        _config: &crate::config::Config,
    ) -> Result<Box<dyn super::ConfiguredCop>, String> {
        // No parameters; `Severity`, `AutoCorrect` and the minimum target
        // Ruby version are applied by the runner.
        Ok(Box::new(Config))
    }

    fn native_autocorrect(&self) -> bool {
        true
    }
}

impl super::ConfiguredCop for Config {
    fn investigate(&self, file: &super::FileContext<'_>) -> Vec<Offense> {
        let whitequark = file.config.parser_engine() == "parser_whitequark";
        check(file.source, &file.parse.node(), whitequark)
    }
}

/// Runs the cop over one parsed file.
pub fn check(source: &SourceFile, root: &Node<'_>, whitequark: bool) -> Vec<Offense> {
    let mut v = Checker {
        source,
        whitequark,
        offenses: vec![],
    };
    v.visit(root);
    v.offenses
}

struct Checker<'a> {
    source: &'a SourceFile,
    /// parser_whitequark: spaced signs fold into numeric literals.
    whitequark: bool,
    offenses: Vec<Offense>,
}

impl<'pr> Visit<'pr> for Checker<'_> {
    fn visit_call_node(&mut self, node: &CallNode<'pr>) {
        self.on_send(node);
        ruby_prism::visit_call_node(self, node);
    }
}

/// Parser's arguments of a call: the `ArgumentsNode`'s plus a `&blk`.
/// `None` when the call has a literal block (a `block` node in Parser).
fn parser_args<'pr>(call: &CallNode<'pr>) -> Option<Vec<Node<'pr>>> {
    let mut args: Vec<Node<'pr>> = call
        .arguments()
        .map(|a| a.arguments().iter().collect())
        .unwrap_or_default();
    match call.block() {
        Some(b) if b.as_block_argument_node().is_some() => args.push(b),
        Some(_) => return None,
        None => {}
    }
    Some(args)
}

/// `(send <recv> :name)` with no arguments: the receiver.
fn bare_send<'pr>(node: &Node<'pr>, name: &[u8]) -> Option<Node<'pr>> {
    let call = node.as_call_node()?;
    if call.name().as_slice() != name || call.is_safe_navigation() {
        return None;
    }
    if !parser_args(&call)?.is_empty() {
        return None;
    }
    call.receiver()
}

/// `(send $(const {nil? cbase} :Dir) :name $_)`: the const and the argument.
fn dir_send<'pr>(node: &Node<'pr>, name: &[u8]) -> Option<(Node<'pr>, Node<'pr>)> {
    let call = node.as_call_node()?;
    if call.name().as_slice() != name || call.is_safe_navigation() {
        return None;
    }
    let recv = call.receiver()?;
    if !util::is_global_const(&recv, &[b"Dir"]) {
        return None;
    }
    let mut args = parser_args(&call)?;
    if args.len() != 1 {
        return None;
    }
    Some((recv, args.pop().unwrap()))
}

impl Checker<'_> {
    /// The value of `(int n)`, as far as the patterns need it (`0` or `2`).
    fn small_int(&self, node: &Node<'_>) -> Option<u32> {
        let mut negate = false;
        let folded = node
            .as_call_node()
            .filter(|_| self.whitequark)
            .and_then(|sign| {
                negate = sign.name().as_slice() == b"-@";
                util::signed_numeric(&sign)
            });
        let node = folded.as_ref().unwrap_or(node);
        if let Some(int) = node.as_integer_node() {
            let value = int.value();
            let (negative, digits) = value.to_u32_digits();
            let negative = negative != negate;
            let len = digits.iter().rposition(|&d| d != 0).map_or(0, |i| i + 1);
            return match &digits[..len] {
                [] => Some(0),
                [d] if !negative => Some(*d),
                _ => None,
            };
        }
        if node.as_source_line_node().is_some() {
            let line = util::line0(self.source, node.location().start() as usize) + 1;
            return u32::try_from(line).ok();
        }
        None
    }

    fn on_send(&mut self, node: &CallNode<'_>) {
        let name = node.name();
        let name = name.as_slice();
        if !matches!(name, b"==" | b"!=" | b">" | b"empty?" | b"none?") {
            return;
        }
        if node.is_safe_navigation() {
            return;
        }
        // `return if node.block_literal?`; a `&blk` is an argument, which
        // none of the patterns allows here.
        if node.block().is_some() {
            return;
        }
        let Some(recv) = node.receiver() else {
            return;
        };
        let args: Vec<Node<'_>> = node
            .arguments()
            .map(|a| a.arguments().iter().collect())
            .unwrap_or_default();
        let matched = match name {
            b"empty?" if args.is_empty() => dir_send(&recv, b"children"),
            b"none?" if args.is_empty() => dir_send(&recv, b"each_child"),
            b"==" | b"!=" | b">" if args.len() == 1 => {
                let inner = bare_send(&recv, b"size");
                match (inner, self.small_int(&args[0])) {
                    (Some(inner), Some(2)) => dir_send(&inner, b"entries"),
                    (Some(inner), Some(0)) => dir_send(&inner, b"children"),
                    _ => None,
                }
            }
            _ => None,
        };
        let Some((const_node, arg_node)) = matched else {
            return;
        };
        let bang: &[u8] = if matches!(name, b"!=" | b">") {
            b"!"
        } else {
            b""
        };
        let mut replacement = bang.to_vec();
        let c = const_node.location();
        self.source
            .buffer_bytes(c.start() as usize, c.end() as usize, &mut replacement);
        replacement.extend_from_slice(b".empty?(");
        let a = arg_node.location();
        self.source
            .buffer_bytes(a.start() as usize, a.end() as usize, &mut replacement);
        replacement.push(b')');
        let message = format!("Use `{}` instead.", String::from_utf8_lossy(&replacement));
        let (begin, end) = util::send_range(node);
        self.offenses.push(util::offense(
            COP_NAME,
            Severity::Convention,
            message,
            begin,
            end,
            Some(vec![Edit {
                begin,
                end,
                replacement,
                replacement_json: None,
            }]),
        ));
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    /// (offense source, message, corrected source) for each offense.
    fn run(src: &str) -> Vec<(String, String, String)> {
        run_engine(src, false)
    }

    /// `run` with spaced signs folded into literals (parser_whitequark) or not.
    fn run_engine(src: &str, whitequark: bool) -> Vec<(String, String, String)> {
        let result = ruby_prism::parse(src.as_bytes());
        assert!(result.errors().next().is_none(), "syntax error in {src:?}");
        let file = SourceFile::from_bytes("t.rb".into(), src.as_bytes().to_vec());
        let mut offs = check(&file, &result.node(), whitequark);
        offs.sort_by_key(|o| o.begin);
        offs.iter()
            .map(|o| {
                let mut out = src.as_bytes().to_vec();
                for e in o.edits.iter().rev() {
                    out.splice(e.begin..e.end, e.replacement.iter().copied());
                }
                (
                    src[o.begin..o.end].to_string(),
                    o.message.clone(),
                    String::from_utf8(out).unwrap(),
                )
            })
            .collect()
    }

    fn one(src: &str) -> (String, String, String) {
        let mut v = run(src);
        assert_eq!(v.len(), 1, "{src}");
        v.pop().unwrap()
    }

    #[test]
    fn offenses() {
        assert_eq!(
            one("Dir.entries('d').size == 2"),
            (
                "Dir.entries('d').size == 2".into(),
                "Use `Dir.empty?('d')` instead.".into(),
                "Dir.empty?('d')".into()
            )
        );
        assert_eq!(one("Dir.entries('d').size != 2").2, "!Dir.empty?('d')");
        assert_eq!(one("Dir.entries('d').size > 0x2").2, "!Dir.empty?('d')");
        assert_eq!(one("::Dir.children(x).size == 0").2, "::Dir.empty?(x)");
        assert_eq!(one("Dir.children(x).size == -0").2, "Dir.empty?(x)");
        assert_eq!(one("Dir.children(x).empty?").2, "Dir.empty?(x)");
        assert_eq!(one("!Dir.each_child(x).none?").2, "!Dir.empty?(x)");
        assert_eq!(one("Dir.children(&b).empty?").2, "Dir.empty?(&b)");
        assert_eq!(one("Dir::children(*a).empty?()").2, "Dir.empty?(*a)");
        assert_eq!(
            one("\nDir.entries(x).size == __LINE__").2,
            "\nDir.empty?(x)"
        );
        assert_eq!(
            one("Dir.\n  entries('d').size == 2").0,
            "Dir.\n  entries('d').size == 2"
        );
    }

    #[test]
    fn no_offenses() {
        for src in [
            "Dir.each_child(x).none? { |f| f }",
            "Dir.each_child(x).none?(&b)",
            "Dir.children(x).empty? { }",
            "Dir.children(x) { }.empty?",
            "Dir&.children(x).empty?",
            "Dir.children(x)&.empty?",
            "Dir.children(x, y).empty?",
            "Dir.children.empty?",
            "Foo::Dir.children(x).empty?",
            "Dir.entries(x).size == 0",
            "Dir.children(x).size == 2",
            "Dir.entries(x).size(1) == 2",
            "Dir.entries(x).size { } == 2",
            "Dir.entries(x)&.size == 2",
            "Dir.entries(x).size == (2)",
            "Dir.entries(x).size == 2.0",
            "Dir.entries(x).size == -2",
            "Dir.entries(x).size == __LINE__",
            "Dir.entries(x).size >= 2",
            "Dir.empty?(x)",
        ] {
            assert!(run(src).is_empty(), "{src}");
        }
    }

    #[test]
    fn spaced_signs_fold_under_whitequark() {
        for src in [
            "Dir.entries(x).size == + 2",
            "Dir.children(x).size == - 0",
            "Dir.children(x).size > + 0",
        ] {
            assert_eq!(run_engine(src, true).len(), 1, "{src}");
            assert!(run_engine(src, false).is_empty(), "{src}");
        }
        assert!(run_engine("Dir.entries(x).size == - 2", true).is_empty());
        assert!(run_engine("Dir.children(x).size == - -0", true).is_empty());
    }
}
