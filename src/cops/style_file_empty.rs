//! `Style/FileEmpty`, matched directly on Prism's AST.
//!
//! Upstream (rubocop 1.92.3) has one callback, `on_send` (not `on_csend`),
//! restricted to `>= != == zero? empty?`, and the `offensive?` pattern:
//!
//! ```text
//! (send $(const {nil? cbase} {:File :FileTest}) :zero? $_)
//! (send (send $C :size $_) {:== :>=} (int 0))
//! (send (send (send $C :size $_) :!) {:== :>=} (int 0))
//! (send (send $C :size $_) :zero?)
//! (send (send $C {:read :binread} $_) {:!= :==} (str empty?))
//! (send (send (send $C {:read :binread} $_) :!) {:!= :==} (str empty?))
//! (send (send $C {:read :binread} $_) :empty?)
//! ```
//!
//! In Prism every `send` is a `CallNode` without safe navigation; an inner
//! `send` has no literal block (Parser wraps it in a `block` node), while the
//! outer one may (`on_send` sees the block's `send`, whose range excludes
//! the block). `$_` is exactly one Parser argument (a `&blk` counts). `(int
//! 0)` is an `IntegerNode` of value zero (`-0`, `0x0`, ...), `(str empty?)` a
//! Parser `str` ([`is_parser_str`]: not an empty heredoc or `%()`, which are
//! childless `dstr`s) with an empty value. The offense is the outer `send`;
//! the correction replaces it with `!` (for `== ` on a negation and for
//! `>=`/`!=` on a plain call) followed by `<const>.empty?(<arg>)`.

use super::bundler_gem_comment::gem_declaration::{
    StrCtx, is_parser_str, parser_arguments, parser_str_value,
};
use super::util::{is_global_const, send_range};
use crate::offense::{Edit, Offense, Severity};
use ruby_prism::{CallNode, Node, Visit};

pub const COP_NAME: &str = "Style/FileEmpty";
pub const COP: super::Cop = super::Cop {
    native: Some(&FileEmpty),
    status: super::Status::Verified,
    notes: "copdiff specs+default+src 17/17, difftest repos/specs (15) and -a/-A repos+minicorpus (30) 0 diffs; edge file (`&.`, blocks/numblock/itblock, `- 0`/`0x0`, `%()`/`\\`-newline/`\\u{}` empty strings, `...`/anonymous args, CRLF, multibyte, iso-8859-1 -A) at 2.3/2.7/3.3 prism/3.4 prism+whitequark, Safe/SafeAutoCorrect true; fixed: Prism translation makes `\"\\<nl>\"` a dstr",
};

/// The native-cop hook ([`super::NativeCop`]).
pub struct FileEmpty;

impl super::NativeCop for FileEmpty {
    fn name(&self) -> &'static str {
        COP_NAME
    }

    fn configure(
        &self,
        cop_config: &crate::config::CopConfig,
        config: &crate::config::Config,
    ) -> Result<Box<dyn super::ConfiguredCop>, String> {
        // No parameters. `Offense#correction_safe` is `safe_autocorrect?`
        // (`Safe: false` by default).
        let fetch = |k: &str| cop_config.get(k).is_none_or(|v| v.truthy());
        Ok(Box::new(Configured {
            safe: fetch("Safe") && fetch("SafeAutoCorrect"),
            fold_signed: config.parser_engine() == "parser_whitequark",
            prism: config.parser_engine() == "parser_prism",
        }))
    }

    fn native_autocorrect(&self) -> bool {
        true
    }
}

struct Configured {
    safe: bool,
    /// parser_whitequark (every target version) lexes `- 0` (a sign, a space,
    /// then an unsigned literal) as one `(int 0)`; Prism keeps a `-@` call.
    fold_signed: bool,
    /// `parser_prism`: Prism's Parser translation builds a childless `dstr`
    /// for a non-heredoc literal whose content has a newline but whose value
    /// is empty (`"\<newline>"`), which parser_whitequark keeps a `str`.
    prism: bool,
}

impl super::ConfiguredCop for Configured {
    fn investigate(&self, file: &super::FileContext<'_>) -> Vec<Offense> {
        use std::os::unix::ffi::OsStrExt;
        let mut offenses = check(
            file.source,
            &file.parse.node(),
            file.path.as_os_str().as_bytes(),
            self.fold_signed,
            self.prism,
        );
        for o in &mut offenses {
            o.correction_safe = self.safe;
        }
        offenses
    }
}

/// Runs the cop over one parsed file; `path` is the value of `__FILE__`.
pub fn check(
    source: &crate::source::SourceFile,
    root: &Node<'_>,
    path: &[u8],
    fold_signed: bool,
    prism: bool,
) -> Vec<Offense> {
    let mut v = Checker {
        source,
        path,
        fold_signed,
        prism,
        buffer: std::cell::OnceCell::new(),
        offenses: vec![],
    };
    v.visit(root);
    v.offenses
}

struct Checker<'a> {
    source: &'a crate::source::SourceFile,
    path: &'a [u8],
    fold_signed: bool,
    prism: bool,
    /// [`crate::source::SourceFile::buffer_source`], computed on first use.
    buffer: std::cell::OnceCell<Option<(Vec<u8>, Vec<u32>)>>,
    offenses: Vec<Offense>,
}

const FILE_CLASSES: &[&[u8]] = &[b"File", b"FileTest"];

/// A plain Parser `send` (no `&.`, no literal block).
fn plain_send<'pr>(node: &Node<'pr>) -> Option<CallNode<'pr>> {
    let c = node.as_call_node()?;
    if c.is_safe_navigation() || c.block().is_some_and(|b| b.as_block_node().is_some()) {
        return None;
    }
    Some(c)
}

/// `(send $(const {nil? cbase} {:File :FileTest}) {methods} $_)`.
fn file_call<'pr>(node: &Node<'pr>, methods: &[&[u8]]) -> Option<(Node<'pr>, Node<'pr>)> {
    let c = plain_send(node)?;
    if !methods.contains(&c.name().as_slice()) {
        return None;
    }
    let recv = c.receiver()?;
    if !is_global_const(&recv, FILE_CLASSES) {
        return None;
    }
    let mut args = parser_arguments(&c);
    if args.len() != 1 {
        return None;
    }
    Some((recv, args.pop()?))
}

/// `(send X :!)`: the negated `X`.
fn negated<'pr>(node: &Node<'pr>) -> Option<Node<'pr>> {
    let c = plain_send(node)?;
    if c.name().as_slice() != b"!" || !parser_arguments(&c).is_empty() {
        return None;
    }
    c.receiver()
}

/// `(int 0)`. With `fold_signed`, a sign call on an unsigned integer
/// literal (`- 0`) is the folded literal Parser builds.
fn is_int_zero(node: &Node<'_>, fold_signed: bool) -> bool {
    let folded = node
        .as_call_node()
        .filter(|_| fold_signed)
        .and_then(|c| super::util::signed_numeric(&c));
    folded
        .as_ref()
        .unwrap_or(node)
        .as_integer_node()
        .is_some_and(|i| {
            let value = i.value();
            let (_, digits) = value.to_u32_digits();
            digits.iter().all(|&d| d == 0)
        })
}

impl Checker<'_> {
    /// `Node#source`: the raw range `begin..end` as Parser's buffer holds it
    /// (UTF-8, CRLF as LF).
    fn buffer_slice(&self, begin: usize, end: usize) -> Vec<u8> {
        match self.buffer.get_or_init(|| self.source.buffer_source()) {
            None => self.source.raw[begin..end].to_vec(),
            Some((buf, map)) => {
                let at = |raw: usize| map.partition_point(|&r| (r as usize) < raw);
                buf[at(begin)..at(end)].to_vec()
            }
        }
    }

    fn node_source(&self, node: &Node<'_>) -> Vec<u8> {
        let l = node.location();
        self.buffer_slice(l.start() as usize, l.end() as usize)
    }

    fn is_empty_str(&self, node: &Node<'_>) -> bool {
        let ctx = StrCtx {
            path: self.path,
            source: self.source,
        };
        if !is_parser_str(node) || !parser_str_value(node, ctx).is_some_and(|v| v.is_empty()) {
            return false;
        }
        // An empty value from non-empty content (line continuations, `\u{}`):
        // a `%`-literal is a childless `dstr` under both engines, and under
        // Prism's translation so is any literal whose content has a newline.
        let Some(s) = node.as_string_node() else {
            return true;
        };
        let open = s.opening_loc().map_or(&b""[..], |l| l.as_slice());
        let content = s.content_loc().as_slice();
        !(open.starts_with(b"%") || (self.prism && content.contains(&b'\n')))
    }

    /// `offensive?`: the captured constant and argument, and whether the
    /// outer call's receiver is a negation (`node.child_nodes.first.method?(:!)`).
    fn offensive<'pr>(&self, node: &CallNode<'pr>) -> Option<(Node<'pr>, Node<'pr>, bool)> {
        let name = node.name().as_slice();
        let args = parser_arguments(node);
        let recv = node.receiver()?;
        // A receiver that is `(send X :!)` with `X` the inner call, or the
        // inner call itself.
        let inner = |methods: &[&[u8]]| -> Option<(Node<'pr>, Node<'pr>, bool)> {
            if let Some((c, a)) = file_call(&recv, methods) {
                return Some((c, a, false));
            }
            let x = negated(&recv)?;
            let (c, a) = file_call(&x, methods)?;
            Some((c, a, true))
        };
        match name {
            b"zero?" if args.len() == 1 => {
                if !is_global_const(&recv, FILE_CLASSES) {
                    return None;
                }
                Some((recv, args.into_iter().next()?, false))
            }
            b"zero?" if args.is_empty() => {
                let (c, a) = file_call(&recv, &[b"size"])?;
                Some((c, a, false))
            }
            b"==" | b">=" if args.len() == 1 && is_int_zero(&args[0], self.fold_signed) => {
                inner(&[b"size"])
            }
            b"==" | b"!=" if args.len() == 1 && self.is_empty_str(&args[0]) => {
                inner(&[b"read", b"binread"])
            }
            b"empty?" if args.is_empty() => {
                let (c, a) = file_call(&recv, &[b"read", b"binread"])?;
                Some((c, a, false))
            }
            _ => None,
        }
    }

    fn on_send(&mut self, node: &CallNode<'_>) {
        if node.is_safe_navigation() {
            return;
        }
        let Some((const_node, arg_node, negated)) = self.offensive(node) else {
            return;
        };
        let name = node.name().as_slice();
        let bang = (name == b"==" && negated) || ((name == b">=" || name == b"!=") && !negated);
        let const_src = self.node_source(&const_node);
        let arg_src = self.node_source(&arg_node);
        let message = format!(
            "Use `{}.empty?({})` instead.",
            String::from_utf8_lossy(&const_src),
            String::from_utf8_lossy(&arg_src)
        );
        let mut replacement = Vec::new();
        if bang {
            replacement.push(b'!');
        }
        replacement.extend_from_slice(&const_src);
        replacement.extend_from_slice(b".empty?(");
        replacement.extend_from_slice(&arg_src);
        replacement.push(b')');
        let (begin, end) = send_range(node);
        if self
            .offenses
            .iter()
            .any(|o| o.begin == begin && o.end == end)
        {
            return;
        }
        self.offenses.push(Offense {
            cop_name: COP_NAME.to_string(),
            severity: Severity::Convention,
            message,
            begin,
            end,
            correctable: true,
            edits: vec![Edit {
                begin,
                end,
                replacement,
                replacement_json: None,
            }],
            ..Default::default()
        });
    }
}

impl<'pr> Visit<'pr> for Checker<'_> {
    fn visit_call_node(&mut self, node: &CallNode<'pr>) {
        self.on_send(node);
        ruby_prism::visit_call_node(self, node);
    }
}
