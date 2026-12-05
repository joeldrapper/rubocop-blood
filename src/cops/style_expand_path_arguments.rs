//! `Style/ExpandPathArguments`, matched on Prism's AST.
//!
//! Upstream's `on_send` (no `on_csend`) on `expand_path` tries three
//! patterns, all on `send`s (no `&.` anywhere):
//!
//! - `(send (const {nil? cbase} :File) :expand_path $_ $_)`: exactly two
//!   Parser arguments (a `&blk` counts, a literal block does not). It flags
//!   when the second argument's source is `__FILE__` and the first is a
//!   Parser `str` (`__FILE__` itself is a `str` in Parser, a multi-line
//!   literal is a `dstr`). The path is the first argument's *source* minus
//!   its first and last character (`'..'` gives `..`, `%q(..)` gives
//!   `q(..`), split on `/` the way `String#split` does (trailing empty
//!   fields dropped). The offense is the selector.
//! - `Pathname(__FILE__).parent.expand_path` and
//!   `{,::}Pathname.new(__FILE__).parent.expand_path` (no arguments to
//!   `parent`/`expand_path`, one to `Pathname`/`new`, no literal block on
//!   the inner calls): the offense is the whole `send`.
//!
//! Corrections only replace and remove, so they are edits. Quirk kept: the
//! depth-1 correction replaces both arguments with `__dir__` even when the
//! message suggests keeping a path (`'./foo'`).

use super::bundler_gem_comment::gem_declaration::is_parser_str;
use super::util::{is_global_const, literal_block, offense, parser_args, send_range};
use crate::offense::{Edit, Offense, Severity};
use crate::source::SourceFile;
use ruby_prism::{CallNode, Node, Visit};

pub const COP_NAME: &str = "Style/ExpandPathArguments";

const PATHNAME_MSG: &str =
    "Use `Pathname(__dir__).expand_path` instead of `Pathname(__FILE__).parent.expand_path`.";
const PATHNAME_NEW_MSG: &str = "Use `Pathname.new(__dir__).expand_path` instead of \
                                `Pathname.new(__FILE__).parent.expand_path`.";

/// This cop's entry ([`super::Cop`]).
pub const COP: super::Cop = super::Cop {
    status: super::Status::Verified,
    native: Some(&ExpandPathArguments),
    notes: "0 diffs on the spec corpus, 5 repos (src + default), difftest -a/-A (rails, mastodon, discourse, rubocop specs) and an ISO-8859-1 fixture at Ruby 2.7 and 3.4; path taken from the literal's source minus its first and last character, as upstream",
};

pub struct ExpandPathArguments;

struct Configured;

impl super::NativeCop for ExpandPathArguments {
    fn name(&self) -> &'static str {
        COP_NAME
    }

    fn configure(
        &self,
        _cop_config: &crate::config::CopConfig,
        _config: &crate::config::Config,
    ) -> Result<Box<dyn super::ConfiguredCop>, String> {
        Ok(Box::new(Configured))
    }

    fn native_autocorrect(&self) -> bool {
        true
    }
}

impl super::ConfiguredCop for Configured {
    fn investigate(&self, file: &super::FileContext<'_>) -> Vec<Offense> {
        check(file.source, &file.parse.node())
    }
}

pub fn check(source: &SourceFile, root: &Node<'_>) -> Vec<Offense> {
    let mut v = Checker {
        source,
        offenses: vec![],
    };
    v.visit(root);
    v.offenses
}

struct Checker<'s> {
    source: &'s SourceFile,
    offenses: Vec<Offense>,
}

fn range(node: &Node<'_>) -> (usize, usize) {
    let l = node.location();
    (l.start() as usize, l.end() as usize)
}

fn edit(begin: usize, end: usize, text: &str) -> Edit {
    Edit {
        begin,
        end,
        replacement: text.as_bytes().to_vec(),
        replacement_json: None,
    }
}

/// A plain `send` (no `&.`) named `name`.
fn is_send(call: &CallNode<'_>, name: &[u8]) -> bool {
    call.name().as_slice() == name && !call.is_safe_navigation()
}

/// A Parser `send` part of the receiver chain: a call with no literal block.
fn inner_send<'pr>(node: Option<Node<'pr>>, name: &[u8]) -> Option<CallNode<'pr>> {
    let call = node?.as_call_node()?;
    (is_send(&call, name) && literal_block(&call).is_none()).then_some(call)
}

/// `String#split('/')`: fields between separators, trailing empties dropped.
fn split(path: &str) -> Vec<&str> {
    let mut v: Vec<&str> = path.split('/').collect();
    while v.last() == Some(&"") {
        v.pop();
    }
    v
}

fn depth(path: &str) -> usize {
    split(path).into_iter().filter(|p| *p != ".").count()
}

fn parent_path(path: &str) -> String {
    let mut v: Vec<&str> = split(path).into_iter().filter(|p| *p != ".").collect();
    if let Some(i) = v.iter().position(|p| *p == "..") {
        v.remove(i);
    }
    v.join("/")
}

/// `strip_surrounded_quotes!`: the source without its first and last
/// character.
fn strip_surrounded(text: &str) -> String {
    let mut s = text.to_string();
    s.pop();
    if !s.is_empty() {
        s.remove(0);
    }
    s
}

impl Checker<'_> {
    fn text(&self, node: &Node<'_>) -> String {
        let (b, e) = range(node);
        self.source.text(b, e).into_owned()
    }

    fn is_file(&self, node: &Node<'_>) -> bool {
        self.text(node) == "__FILE__"
    }

    fn file_expand_path(&mut self, call: &CallNode<'_>) -> bool {
        if !call
            .receiver()
            .is_some_and(|r| is_global_const(&r, &[b"File"]))
        {
            return false;
        }
        let args = parser_args(call.arguments(), call.block());
        let [current, default_dir] = args.as_slice() else {
            return false;
        };
        if !self.is_file(default_dir) || !is_parser_str(current) {
            return true;
        }
        let path = strip_surrounded(&self.text(current));
        let parent = parent_path(&path);
        let new_path = if parent.is_empty() {
            String::new()
        } else {
            format!("'{parent}', ")
        };
        let d = depth(&path);
        let new_default_dir = if d == 0 { "__FILE__" } else { "__dir__" };
        let message = format!(
            "Use `expand_path({new_path}{new_default_dir})` instead of `expand_path('{path}', __FILE__)`."
        );
        let edits = match d {
            0 | 1 => {
                let (b, _) = range(&args[0]);
                let (_, e) = range(args.last().expect("two arguments"));
                vec![edit(b, e, new_default_dir)]
            }
            _ => {
                let (cb, ce) = range(current);
                let (db, de) = range(default_dir);
                vec![
                    edit(cb, ce, &format!("'{parent}'")),
                    edit(db, de, "__dir__"),
                ]
            }
        };
        let sel = call.message_loc().expect("expand_path selector");
        self.offenses.push(offense(
            COP_NAME,
            Severity::Convention,
            message,
            sel.start() as usize,
            sel.end() as usize,
            Some(edits),
        ));
        true
    }

    fn pathname_parent_expand_path(&mut self, call: &CallNode<'_>) {
        if super::util::has_parser_args(call) {
            return;
        }
        let Some(parent) = inner_send(call.receiver(), b"parent") else {
            return;
        };
        if super::util::has_parser_args(&parent) {
            return;
        }
        let Some(ctor) = parent.receiver().and_then(|n| n.as_call_node()) else {
            return;
        };
        if literal_block(&ctor).is_some() {
            return;
        }
        let message = if is_send(&ctor, b"Pathname") && ctor.receiver().is_none() {
            PATHNAME_MSG
        } else if is_send(&ctor, b"new")
            && ctor
                .receiver()
                .is_some_and(|r| is_global_const(&r, &[b"Pathname"]))
        {
            PATHNAME_NEW_MSG
        } else {
            return;
        };
        let args = parser_args(ctor.arguments(), ctor.block());
        let [dir] = args.as_slice() else {
            return;
        };
        if !self.is_file(dir) {
            return;
        }
        let (db, de) = range(dir);
        let mut edits = vec![edit(db, de, "__dir__")];
        if let Some(dot) = parent.call_operator_loc() {
            edits.push(edit(dot.start() as usize, dot.end() as usize, ""));
        }
        let sel = parent.message_loc().expect("parent selector");
        edits.push(edit(sel.start() as usize, sel.end() as usize, ""));
        let (begin, end) = send_range(call);
        self.offenses.push(offense(
            COP_NAME,
            Severity::Convention,
            message.to_string(),
            begin,
            end,
            Some(edits),
        ));
    }
}

impl<'pr> Visit<'pr> for Checker<'_> {
    fn visit_call_node(&mut self, node: &CallNode<'pr>) {
        if is_send(node, b"expand_path") && !self.file_expand_path(node) {
            self.pathname_parent_expand_path(node);
        }
        ruby_prism::visit_call_node(self, node);
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    fn run(src: &str) -> Vec<(String, String)> {
        let source =
            SourceFile::from_bytes(std::path::PathBuf::from("t.rb"), src.as_bytes().to_vec());
        let result = ruby_prism::parse(src.as_bytes());
        assert!(result.errors().next().is_none(), "syntax error in {src:?}");
        check(&source, &result.node())
            .into_iter()
            .map(|o| (src[o.begin..o.end].to_string(), o.message))
            .collect()
    }

    #[test]
    fn paths() {
        assert_eq!(depth(".."), 1);
        assert_eq!(depth("../.."), 2);
        assert_eq!(depth("."), 0);
        assert_eq!(depth("../"), 1);
        assert_eq!(parent_path("../.."), "..");
        assert_eq!(parent_path("./../foo"), "foo");
        assert_eq!(parent_path("/a/"), "/a");
    }

    #[test]
    fn flags() {
        assert_eq!(
            run("File.expand_path('../..', __FILE__)"),
            vec![(
                "expand_path".to_string(),
                "Use `expand_path('..', __dir__)` instead of `expand_path('../..', __FILE__)`."
                    .to_string()
            )]
        );
        assert_eq!(run("::File.expand_path('.', __FILE__)").len(), 1);
        assert_eq!(
            run("Pathname(__FILE__).parent.expand_path")[0].0,
            "Pathname(__FILE__).parent.expand_path"
        );
        assert_eq!(
            run("::Pathname.new(__FILE__).parent.expand_path {}").len(),
            1
        );
        assert!(run("File&.expand_path('..', __FILE__)").is_empty());
        assert!(run("File.expand_path('..', __dir__)").is_empty());
        assert!(run("Pathname(__FILE__).parent&.expand_path").is_empty());
        assert!(run("Pathname(__FILE__).parent {}.expand_path").is_empty());
        assert!(run("Foo::Pathname.new(__FILE__).parent.expand_path").is_empty());
    }
}
