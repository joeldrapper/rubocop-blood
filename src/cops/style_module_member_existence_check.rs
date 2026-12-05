//! `Style/ModuleMemberExistenceCheck`, matched on Prism's AST.
//!
//! Upstream (rubocop 1.92.3) `on_send`/`on_csend` (restricted to
//! `class_variables`, `instance_methods`, `private_instance_methods`,
//! `protected_instance_methods`, `public_instance_methods`) takes the send's
//! Parser parent and matches it against `module_member_inclusion?`:
//!
//! ```text
//! (call
//!   {(call _ %METHODS_WITH_INHERIT_PARAM _?) (call _ %METHODS_WITHOUT_INHERIT_PARAM)}
//!   {:include? :member?}
//!   _)
//! ```
//!
//! then requires `simple_method_argument?` of both the send and the parent.
//! The offense runs from the send's selector to the end of the parent, and
//! the correction replaces that range with the predicate call.
//!
//! Note the pattern inspects the parent's *receiver*, not the send that
//! triggered the callback: the send can also be the parent's only argument
//! (`y.instance_methods.include?(instance_methods)`), and upstream then adds
//! a second offense from that argument's selector to the parent's end, with
//! its replacement built from the argument. That quirk is reproduced: the
//! port walks every `include?`/`member?` call matching the pattern and checks
//! both its receiver and its argument as `node`.
//!
//! Parser to Prism:
//! - `send`/`csend` is a `CallNode`. A call with a literal block is wrapped
//!   in Parser's `block`, so a receiver or argument with a literal block is
//!   not a `call` (no match, and its parent is the `block`); the parent's own
//!   literal block is outside its `send` range (`util::send_range`).
//! - Parser's arguments are Prism's `arguments()` plus a block-pass in
//!   `block()`. `splat_argument?` is a `splat` (Prism `SplatNode` with an
//!   expression; the anonymous `*` is Parser's `forwarded_restarg`, which is
//!   not a splat), `block_argument?` a last block-pass, and `hash_type?` a
//!   braced or braceless hash (rubocop-ast does not emit `kwargs`).
//! - Sources (`Node#source`) read through `SourceFile::text` (CRLF as LF).

use super::util::{literal_block, offense, send_range};
use crate::config::{Config, CopConfig};
use crate::offense::{Edit, Offense, Severity};
use ruby_prism::{CallNode, Node, Visit};

pub const COP_NAME: &str = "Style/ModuleMemberExistenceCheck";

pub const COP: super::Cop = super::Cop {
    status: super::Status::Verified,
    native: Some(&ModuleMemberExistenceCheck),
    notes: "0 diffs: spec corpus, real repos (default and own config), edge cases (argument-send double offense, \
            forwarded `*`/`...`, block-pass, kwargs, blocks, `&.`, CRLF, BOM, multibyte, heredoc); -a/-A autocorrect. No options.",
};

pub struct ModuleMemberExistenceCheck;

struct Cfg;

impl super::NativeCop for ModuleMemberExistenceCheck {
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
        let mut w = Walker {
            file,
            offenses: vec![],
        };
        w.visit(&file.parse.node());
        w.offenses
    }
}

/// `METHOD_REPLACEMENTS` (the keys are `RESTRICT_ON_SEND`).
fn replacement_method(name: &[u8]) -> Option<&'static str> {
    Some(match name {
        b"class_variables" => "class_variable_defined?",
        b"instance_methods" => "method_defined?",
        b"private_instance_methods" => "private_method_defined?",
        b"protected_instance_methods" => "protected_method_defined?",
        b"public_instance_methods" => "public_method_defined?",
        _ => return None,
    })
}

/// `METHODS_WITHOUT_INHERIT_PARAM`.
fn without_inherit_param(name: &[u8]) -> bool {
    name == b"class_variables"
}

/// A Parser argument of a call: Prism's arguments, then a block-pass.
enum Arg<'pr> {
    Node(Node<'pr>),
    BlockPass,
}

/// The call's Parser arguments (`node.arguments`).
fn parser_args<'pr>(call: &CallNode<'pr>) -> Vec<Arg<'pr>> {
    let mut args: Vec<Arg<'pr>> = call
        .arguments()
        .map(|a| a.arguments().iter().map(Arg::Node).collect())
        .unwrap_or_default();
    if call
        .block()
        .is_some_and(|b| b.as_block_argument_node().is_some())
    {
        args.push(Arg::BlockPass);
    }
    args
}

/// A Parser `send`/`csend` (not wrapped in a `block`).
fn as_send<'pr>(node: &Node<'pr>) -> Option<CallNode<'pr>> {
    node.as_call_node().filter(|c| literal_block(c).is_none())
}

/// The receiver half of `module_member_inclusion?`:
/// `{(call _ %METHODS_WITH_INHERIT_PARAM _?) (call _ %METHODS_WITHOUT_INHERIT_PARAM)}`.
fn member_list_call(call: &CallNode<'_>) -> bool {
    let name = call.name().as_slice();
    if replacement_method(name).is_none() {
        return false;
    }
    let n = parser_args(call).len();
    if without_inherit_param(name) {
        n == 0
    } else {
        n <= 1
    }
}

/// `simple_method_argument?`.
fn simple_method_argument(call: &CallNode<'_>) -> bool {
    let args = parser_args(call);
    // `splat_argument?`: any `splat` (or `restarg`) argument.
    if args.iter().any(|a| {
        matches!(a, Arg::Node(n) if n.as_splat_node().is_some_and(|s| s.expression().is_some()))
    }) {
        return false;
    }
    // `block_argument?`: the last argument is a block-pass.
    if matches!(args.last(), Some(Arg::BlockPass)) {
        return false;
    }
    // `node.first_argument&.hash_type?`.
    if matches!(args.first(), Some(Arg::Node(n))
        if n.as_hash_node().is_some() || n.as_keyword_hash_node().is_some())
    {
        return false;
    }
    true
}

struct Walker<'a, 'f> {
    file: &'a super::FileContext<'f>,
    offenses: Vec<Offense>,
}

impl Walker<'_, '_> {
    /// `module_member_inclusion?(parent)` for every `include?`/`member?`
    /// call, then `on_send` for each send whose Parser parent it is.
    fn check_parent(&mut self, parent: &CallNode<'_>) {
        if !matches!(parent.name().as_slice(), b"include?" | b"member?") {
            return;
        }
        let args = parser_args(parent);
        let [Arg::Node(arg)] = args.as_slice() else {
            // One argument exactly; a lone block-pass fails
            // `simple_method_argument?(parent)` anyway.
            return;
        };
        let Some(receiver) = parent.receiver().and_then(|r| as_send(&r)) else {
            return;
        };
        if !member_list_call(&receiver) || !simple_method_argument(parent) {
            return;
        }
        // The sends whose parent is `parent`: its receiver and its argument.
        self.on_send(&receiver, parent, arg);
        if let Some(arg_send) = as_send(arg) {
            self.on_send(&arg_send, parent, arg);
        }
    }

    /// `on_send` for `node` once its parent is known to match.
    fn on_send(&mut self, node: &CallNode<'_>, parent: &CallNode<'_>, parent_arg: &Node<'_>) {
        let name = node.name().as_slice();
        let Some(method) = replacement_method(name) else {
            return;
        };
        if !simple_method_argument(node) {
            return;
        }
        let Some(selector) = node.message_loc() else {
            return;
        };
        let begin = selector.start() as usize;
        let (_, end) = send_range(parent);
        let replacement = self.replacement_for(node, method, parent_arg);
        if self
            .offenses
            .iter()
            .any(|o| o.begin == begin && o.end == end)
        {
            return;
        }
        self.offenses.push(offense(
            COP_NAME,
            Severity::Convention,
            format!("Use `{replacement}` instead."),
            begin,
            end,
            Some(vec![Edit {
                begin,
                end,
                replacement: replacement.into_bytes(),
                replacement_json: None,
            }]),
        ));
    }

    /// `replacement_for`.
    fn replacement_for(&self, node: &CallNode<'_>, method: &str, parent_arg: &Node<'_>) -> String {
        let src = |n: &Node<'_>| {
            let loc = n.location();
            self.file
                .source
                .text(loc.start() as usize, loc.end() as usize)
                .into_owned()
        };
        let member = src(parent_arg);
        // `node.first_argument` (a block-pass was rejected by
        // `simple_method_argument?`).
        let first = node.arguments().and_then(|a| a.arguments().iter().next());
        match first {
            Some(f)
                if !without_inherit_param(node.name().as_slice()) && f.as_true_node().is_none() =>
            {
                format!("{method}({member}, {})", src(&f))
            }
            _ => format!("{method}({member})"),
        }
    }
}

impl<'pr> Visit<'pr> for Walker<'_, '_> {
    fn visit_call_node(&mut self, node: &CallNode<'pr>) {
        self.check_parent(node);
        ruby_prism::visit_call_node(self, node);
    }
}
