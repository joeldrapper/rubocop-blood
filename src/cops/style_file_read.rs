//! `Style/FileRead`, matched directly on Prism's AST.
//!
//! Upstream (rubocop 1.92.3) handles `on_send` for `open` (no `on_csend`):
//!
//! * `file_open?`: `(send (const {nil? cbase} :File) :open $_ (str $MODE)?
//!   $(block-pass (sym :read))?)` over Parser's argument list, where a
//!   `&blk` is the last argument. So the first argument is anything (even a
//!   `&blk` or a splat), an optional `str` mode in `r rt rb r+ r+t r+b`
//!   (a Prism `StringNode`, compared by value: `?r`, `"\x72b"`, `"r\␤b"`
//!   count; `'r' 'b'` is a `dstr`, a heredoc's value ends in a newline), and
//!   an optional `&:read` (`&:"read"` too).
//! * With `&:read` the offense is the `open` send itself. Otherwise it is
//!   the send's parent: `(send _ :read)` with no arguments (so the `open`
//!   call is the receiver; `.`, `::`, a literal block on `read` and the
//!   `recv.read ||= x` / `+= x` targets count, `&.` and `read(&b)` do not),
//!   or `(block _ (args (arg _name)) (send (lvar _name) :read))`: a plain
//!   block (not numbered / `it`) with one required parameter (`|f,|` too,
//!   not `|f; g|`) whose single statement is `f.read` on that parameter.
//! * The correction replaces `open` through the offense's end with
//!   `read(<first argument source>)` or `binread(...)` for a `b` mode.

use crate::config::{Config, CopConfig};
use crate::cops::util::{BlockKind, block_kind, is_global_const, literal_block, offense};
use crate::offense::{Edit, Offense, Severity};
use crate::source::SourceFile;
use ruby_prism::{BlockNode, CallNode, Location, Node, Visit};

pub const COP_NAME: &str = "Style/FileRead";

pub const COP: super::Cop = super::Cop {
    status: super::Status::Verified,
    native: Some(&FileRead),
    notes: "no options; zero diffs: spec corpus, default + src copdiff, repos, rubocop spec suite; edge set (&., numblock/itblock, heredoc/escaped modes, op-assign, CRLF, ISO-8859-1/Shift_JIS); native autocorrect a/A 0 diffs (repos + mini corpus)",
};

pub struct FileRead;

const MODES: &[&[u8]] = &[b"r", b"rt", b"rb", b"r+", b"r+t", b"r+b"];

impl super::NativeCop for FileRead {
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

pub struct Cfg;

impl super::ConfiguredCop for Cfg {
    fn investigate(&self, file: &super::FileContext<'_>) -> Vec<Offense> {
        check(&file.parse.node(), file.source)
    }
}

/// Runs the cop over one parsed file.
pub fn check(root: &Node<'_>, src: &SourceFile) -> Vec<Offense> {
    let mut v = Checker {
        src,
        offenses: Vec::new(),
    };
    v.visit(root);
    v.offenses
}

struct Checker<'s> {
    src: &'s SourceFile,
    offenses: Vec<Offense>,
}

/// What `file_open?` captured.
struct FileOpen<'pr> {
    filename: Node<'pr>,
    binary: bool,
    block_pass: bool,
}

/// `file_open?` on a Prism call.
fn file_open<'pr>(call: &CallNode<'pr>) -> Option<FileOpen<'pr>> {
    if call.is_safe_navigation() || call.name().as_slice() != b"open" {
        return None;
    }
    if !is_global_const(&call.receiver()?, &[b"File"]) {
        return None;
    }
    // Parser's argument list: the arguments, then a `&blk`.
    let mut args: Vec<Node<'pr>> = call
        .arguments()
        .map(|a| a.arguments().iter().collect())
        .unwrap_or_default();
    if let Some(b) = call.block()
        && b.as_block_argument_node().is_some()
    {
        args.push(b);
    }
    let mut it = args.into_iter();
    let filename = it.next()?;
    let mut rest: Vec<Node<'pr>> = it.collect();
    let block_pass = match rest.last() {
        Some(last) if is_block_pass_read(last) => {
            rest.pop();
            true
        }
        _ => false,
    };
    let mode: &[u8] = match rest.as_slice() {
        [] => b"r",
        [m] => {
            let s = m.as_string_node()?;
            let v = s.unescaped();
            MODES.iter().find(|&&x| x == v)?
        }
        _ => return None,
    };
    Some(FileOpen {
        filename,
        binary: mode.ends_with(b"b"),
        block_pass,
    })
}

/// `(block-pass (sym :read))`.
fn is_block_pass_read(node: &Node<'_>) -> bool {
    node.as_block_argument_node()
        .and_then(|b| b.expression())
        .and_then(|e| e.as_symbol_node())
        .is_some_and(|s| s.unescaped() == b"read")
}

/// The `File.open(...)` receiver that upstream's `(send _ :read)` parent
/// check accepts: matched, without `&:read` and without a literal block
/// (Parser's parent would then be the block).
fn open_receiver<'pr>(recv: Option<Node<'pr>>) -> Option<(CallNode<'pr>, FileOpen<'pr>)> {
    let call = recv?.as_call_node()?;
    let fo = file_open(&call)?;
    (!fo.block_pass && literal_block(&call).is_none()).then_some((call, fo))
}

/// `(block _ (args (arg _name)) (send (lvar _name) :read))`.
fn block_read(block: &BlockNode<'_>) -> bool {
    if block_kind(block) != BlockKind::Block {
        return false;
    }
    let Some(params) = block
        .parameters()
        .and_then(|p| p.as_block_parameters_node())
    else {
        return false;
    };
    if params.locals().iter().next().is_some() {
        return false;
    }
    let Some(p) = params.parameters() else {
        return false;
    };
    let rest_ok = p.rest().is_none_or(|r| r.as_implicit_rest_node().is_some());
    if !(rest_ok
        && p.optionals().iter().next().is_none()
        && p.posts().iter().next().is_none()
        && p.keywords().iter().next().is_none()
        && p.keyword_rest().is_none()
        && p.block().is_none())
    {
        return false;
    }
    let mut req = p.requireds().iter();
    let Some(arg) = req.next().and_then(|a| a.as_required_parameter_node()) else {
        return false;
    };
    if req.next().is_some() {
        return false;
    }
    let Some(stmts) = block.body().and_then(|b| b.as_statements_node()) else {
        return false;
    };
    let mut body = stmts.body().iter();
    let (Some(stmt), None) = (body.next(), body.next()) else {
        return false;
    };
    let Some(read) = stmt.as_call_node() else {
        return false;
    };
    if read.name().as_slice() != b"read"
        || read.is_safe_navigation()
        || read.arguments().is_some()
        || read.block().is_some()
    {
        return false;
    }
    read.receiver()
        .and_then(|r| r.as_local_variable_read_node())
        .is_some_and(|l| l.name().as_slice() == arg.name().as_slice())
}

impl Checker<'_> {
    fn add(&mut self, open: &CallNode<'_>, fo: &FileOpen<'_>, begin: usize, end: usize) {
        let method = if fo.binary { "binread" } else { "read" };
        let Some(selector) = open.message_loc() else {
            return;
        };
        // The filename as Parser's buffer holds it (UTF-8, LF line ends).
        let loc = fo.filename.location();
        let mut replacement = format!("{method}(").into_bytes();
        self.src
            .buffer_bytes(loc.start() as usize, loc.end() as usize, &mut replacement);
        replacement.push(b')');
        let edit = Edit {
            begin: selector.start() as usize,
            end,
            replacement,
            replacement_json: None,
        };
        self.offenses.push(offense(
            COP_NAME,
            Severity::Convention,
            format!("Use `File.{method}`."),
            begin,
            end,
            Some(vec![edit]),
        ));
    }

    fn on_call(&mut self, call: &CallNode<'_>) {
        // The `open` send itself: `&:read`, or its literal block as parent.
        if let Some(fo) = file_open(call) {
            let loc = call.location();
            if fo.block_pass {
                self.add(call, &fo, loc.start() as usize, loc.end() as usize);
            } else if let Some(block) = literal_block(call)
                && block_read(&block)
            {
                self.add(call, &fo, loc.start() as usize, loc.end() as usize);
            }
        }
        // `File.open(...).read` with the `open` send as receiver.
        if call.name().as_slice() == b"read"
            && !call.is_safe_navigation()
            && call.arguments().is_none()
            && call.block().is_none_or(|b| b.as_block_node().is_some())
            && let Some((open, fo)) = open_receiver(call.receiver())
        {
            let end = send_end(call);
            self.add(&open, &fo, call.location().start() as usize, end);
        }
    }

    /// `File.open(...).read ||= x` and friends: Parser's `(send recv :read)`.
    fn on_op_write(
        &mut self,
        recv: Option<Node<'_>>,
        safe: bool,
        name: &[u8],
        start: usize,
        message: Option<Location<'_>>,
    ) {
        if safe || name != b"read" {
            return;
        }
        let Some(message) = message else {
            return;
        };
        if let Some((open, fo)) = open_receiver(recv) {
            self.add(&open, &fo, start, message.end() as usize);
        }
    }
}

/// End of the Parser `send` of a call with no arguments: without its
/// literal block.
fn send_end(call: &CallNode<'_>) -> usize {
    if call.block().is_none() {
        return call.location().end() as usize;
    }
    call.closing_loc()
        .or_else(|| call.message_loc())
        .map_or(call.location().end() as usize, |l| l.end() as usize)
}

impl<'pr> Visit<'pr> for Checker<'_> {
    fn visit_call_node(&mut self, node: &CallNode<'pr>) {
        self.on_call(node);
        ruby_prism::visit_call_node(self, node);
    }

    fn visit_call_or_write_node(&mut self, node: &ruby_prism::CallOrWriteNode<'pr>) {
        self.on_op_write(
            node.receiver(),
            node.is_safe_navigation(),
            node.read_name().as_slice(),
            node.location().start() as usize,
            node.message_loc(),
        );
        ruby_prism::visit_call_or_write_node(self, node);
    }

    fn visit_call_and_write_node(&mut self, node: &ruby_prism::CallAndWriteNode<'pr>) {
        self.on_op_write(
            node.receiver(),
            node.is_safe_navigation(),
            node.read_name().as_slice(),
            node.location().start() as usize,
            node.message_loc(),
        );
        ruby_prism::visit_call_and_write_node(self, node);
    }

    fn visit_call_operator_write_node(&mut self, node: &ruby_prism::CallOperatorWriteNode<'pr>) {
        self.on_op_write(
            node.receiver(),
            node.is_safe_navigation(),
            node.read_name().as_slice(),
            node.location().start() as usize,
            node.message_loc(),
        );
        ruby_prism::visit_call_operator_write_node(self, node);
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    fn run(src: &str) -> Vec<(usize, usize, String, String)> {
        let result = ruby_prism::parse(src.as_bytes());
        assert!(result.errors().next().is_none(), "syntax error in {src:?}");
        let sf = SourceFile::from_bytes("t.rb".into(), src.as_bytes().to_vec());
        check(&result.node(), &sf)
            .into_iter()
            .map(|o| {
                let mut out = src.as_bytes().to_vec();
                let e = &o.edits[0];
                out.splice(e.begin..e.end, e.replacement.iter().copied());
                (o.begin, o.end, o.message, String::from_utf8(out).unwrap())
            })
            .collect()
    }

    #[test]
    fn forms() {
        let r = run("File.open(f).read");
        assert_eq!(
            r,
            vec![(0, 17, "Use `File.read`.".into(), "File.read(f)".into())]
        );
        assert_eq!(run("File.open(f, 'rb', &:read)")[0].3, "File.binread(f)");
        assert_eq!(run("File.open(f) { |x| x.read }")[0].3, "File.read(f)");
        assert_eq!(run("::File.open(f).read { }")[0].3, "::File.read(f) { }");
        assert_eq!(run("File.open(f).read ||= 1")[0].3, "File.read(f) ||= 1");
        assert!(run("File.open(f)&.read").is_empty());
        assert!(run("File&.open(f).read").is_empty());
        assert!(run("File.open(f).read(&b)").is_empty());
        assert!(run("File.open(f, 'w').read").is_empty());
        assert!(run("File.open(f, 'r' 'b').read").is_empty());
        assert!(run("File.open(f) { |x; y| x.read }").is_empty());
        assert!(run("g = 1; File.open(f) { |x| g.read }").is_empty());
        assert!(run("File.open(f) { _1.read }").is_empty());
        assert!(run("File.open(f) { |x| x.read }.read").len() == 1);
        assert_eq!(run("File.open(&b).read")[0].3, "File.read(&b)");
    }
}
