//! `Style/FetchEnvVar`, matched directly on Prism's AST.
//!
//! Upstream (rubocop 1.92.3) looks at `(send (const nil? :ENV) :[] $_)` and
//! decides from the node's Parser parent and its nearest `if` ancestor
//! whether the lookup is allowed. Parser shapes this relies on:
//!
//! * The matched node is a Prism `CallNode` `[]` on a bare `ENV` constant,
//!   not safe navigation, with exactly one Parser argument (a `&blk` block
//!   pass counts). `ENV[k] ||= v` and friends are Prism `Index*WriteNode`s
//!   whose Parser lhs is such a send, but its parent is the `or_asgn`/
//!   `and_asgn`/`op_asgn` whose lhs it is, so `assigned?` always allows it:
//!   those nodes never get an offense and are not visited.
//! * Node equality (`==`, `!=`, `any?(node)`, `&`) is Parser's structural
//!   equality, compared through [`ParserEq`] serializations.
//! * The Parser parent: an `ArgumentsNode` is transparent; a `CallNode` or a
//!   call-like `Index*Write`/`Call*Write` lhs is a `send`/`csend` (only a
//!   call written `recv.m = v`/`recv[k] = v` has `loc.operator`, so only
//!   that one is `assignment?`); a call that is a `MatchWriteNode`'s `=~` is
//!   a `match_with_lvasgn`; a call with a literal block has the `block` as
//!   its parent; a `CallTargetNode` (`recv.m` in `a, recv.m = ...`, `for`,
//!   `rescue =>`) is a `send` with a dot; the program's single statement is
//!   the root.
//! * `if_type?` ancestors are Prism `IfNode`/`UnlessNode`s, except the ones
//!   Prism makes of a pattern guard (`in x if y`), which are `if_guard`s.
//! * `condition.child_nodes` is reconstructed for the node kinds whose
//!   Parser children can be a `send`; for the rest it is taken as holding no
//!   `ENV[]` lookup.

use super::util::{ParserEq, literal_block, parser_args, send_range};
use crate::config::{Config, CopConfig};
use crate::offense::{Edit, Offense, Severity};
use ruby_prism::{CallNode, Node, Visit};

pub const COP_NAME: &str = "Style/FetchEnvVar";

pub const COP: super::Cop = super::Cop {
    native: Some(&FetchEnvVar),
    status: super::Status::Verified,
    notes: "0 diffs incl. -a/-A corrections: spec corpus (g01-g03), 5 repos src/default, rubocop spec suite; DefaultToNil true/false, AllowedVariables (ASCII, non-ASCII), TargetRubyVersion 2.7/3.2/3.3/3.4 and ParserEngine parser_prism on the default repos; edge cases (||/&&/op-assign, flags in if/unless/ternary/guards, =~ and match_with_lvasgn, &., numblock/itblock, block pass, heredoc keys, CRLF, ISO-8859-1/Shift_JIS keys with \\x and \\u escapes, binary files under parser_whitequark and parser_prism); a non-array AllowedVariables goes to the bridge",
};

/// The native-cop hook ([`super::NativeCop`]).
pub struct FetchEnvVar;

struct Configured {
    allowed: Vec<Vec<u8>>,
    default_to_nil: bool,
    /// Parser `@parser.version < 33` (static-regexp rule).
    legacy_static_regexp: bool,
}

impl super::NativeCop for FetchEnvVar {
    fn name(&self) -> &'static str {
        COP_NAME
    }

    fn native_autocorrect(&self) -> bool {
        true
    }

    fn configure(
        &self,
        cop_config: &CopConfig,
        config: &Config,
    ) -> Result<Box<dyn super::ConfiguredCop>, String> {
        use crate::config::value::Value;
        // `cop_config['AllowedVariables'].include?(value)`: anything but an
        // array behaves differently (or raises), so leave it to upstream.
        let allowed = match cop_config.get("AllowedVariables") {
            Some(Value::Array(a)) => a
                .iter()
                .filter_map(|v| v.as_str().map(|s| s.as_bytes().to_vec()))
                .collect(),
            _ => return Err("AllowedVariables must be an array".into()),
        };
        Ok(Box::new(Configured {
            allowed,
            default_to_nil: cop_config.get("DefaultToNil").is_none_or(Value::truthy),
            legacy_static_regexp: config.parser_engine() == "parser_whitequark"
                && config.target_ruby_version() < 3.3,
        }))
    }
}

impl super::ConfiguredCop for Configured {
    fn investigate(&self, file: &super::FileContext<'_>) -> Vec<Offense> {
        use std::os::unix::ffi::OsStrExt;
        let enc = file.source.encoding();
        let mut w = Walker {
            cfg: self,
            file,
            eq: ParserEq {
                src: &file.source.raw,
                file_path: Some(file.path.as_os_str().as_bytes()),
                fold_signed_numeric: file.config.parser_engine() == "parser_whitequark",
                stale_heredoc_hash: false,
                legacy_static_regexp: false,
                it_blocks: crate::cops::util::parser_it_blocks(file.config),
                transcoded: !enc.is_binary() && enc.name != "UTF-8",
                numblock: true,
            },
            stack: vec![],
            offenses: vec![],
        };
        w.visit(&file.parse.node());
        w.offenses
    }
}

struct Walker<'a, 'f, 'pr> {
    cfg: &'a Configured,
    file: &'a super::FileContext<'f>,
    eq: ParserEq<'a>,
    /// The Prism ancestors of the node being visited, itself included.
    stack: Vec<Node<'pr>>,
    offenses: Vec<Offense>,
}

/// What upstream asks about the node's Parser parent.
enum Parent {
    /// `node.root?`.
    Root,
    /// A `send`/`csend`.
    Send {
        csend: bool,
        name: Vec<u8>,
        /// `prefix_bang?`.
        prefix_bang: bool,
        /// `children.first`, serialized.
        receiver: Option<Vec<u8>>,
        /// `dot? || safe_navigation?`.
        dot: bool,
        /// `setter_method?` (`assignment?` on a send).
        setter: bool,
    },
    /// An `assignment?` node other than a send, with its first child (its
    /// "lhs") serialized when that child is a node.
    Asgn(Option<Vec<u8>>),
    /// An `or`: its lhs serialized, and whether its own parent is an `or`.
    Or(Vec<u8>, bool),
    Other,
}

const COMPARISON: &[&[u8]] = &[b"==", b"===", b"!=", b"<=", b">=", b">", b"<"];

fn comparison(name: &[u8]) -> bool {
    COMPARISON.contains(&name)
}

fn same(a: &Node<'_>, b: &Node<'_>) -> bool {
    let (la, lb) = (a.location(), b.location());
    la.start() == lb.start() && la.end() == lb.end()
}

fn loc_is(loc: Option<ruby_prism::Location<'_>>, text: &[u8]) -> bool {
    loc.is_some_and(|l| l.as_slice() == text)
}

impl<'pr> Walker<'_, '_, 'pr> {
    fn sexp(&self, node: &Node<'_>) -> Vec<u8> {
        self.eq.sexp(node)
    }

    /// The serialization of `(send recv name *args)` (or `csend`), as
    /// `ParserEq` writes a call without a literal block.
    fn send_sexp(
        &self,
        csend: bool,
        receiver: Option<Node<'_>>,
        name: &[u8],
        args: &[Node<'_>],
    ) -> Vec<u8> {
        let mut out: Vec<u8> = if csend {
            b"(csend".to_vec()
        } else {
            b"(send".to_vec()
        };
        match receiver {
            Some(r) => {
                out.push(b' ');
                out.extend(self.sexp(&r));
            }
            None => out.extend_from_slice(b" nil"),
        }
        out.push(b' ');
        out.extend_from_slice(format!("{}:", name.len()).as_bytes());
        out.extend_from_slice(name);
        for a in args {
            out.push(b' ');
            out.extend(self.sexp(a));
        }
        out.push(b')');
        out
    }

    /// The Parser send of a call, without its literal block.
    fn call_sexp(&self, call: &CallNode<'_>) -> Vec<u8> {
        let args = parser_args(call.arguments(), call.block());
        self.send_sexp(
            call.is_safe_navigation(),
            call.receiver(),
            call.name().as_slice(),
            &args,
        )
    }

    fn check(&mut self, call: &CallNode<'pr>) {
        if call.name().as_slice() != b"[]" || call.is_safe_navigation() {
            return;
        }
        let Some(recv) = call.receiver() else { return };
        if !recv
            .as_constant_read_node()
            .is_some_and(|c| c.name().as_slice() == b"ENV")
        {
            return;
        }
        let args = parser_args(call.arguments(), call.block());
        let [key] = &args[..] else { return };
        let node_sexp = self.call_sexp(call);
        let children = [self.sexp(&recv), self.sexp(key)];
        if self.allowed_var(key) || self.allowable_use(call, &node_sexp, &children) {
            return;
        }
        let kl = key.location();
        let key_src = self
            .file
            .source
            .text(kl.start() as usize, kl.end() as usize);
        let (msg, code) = if self.cfg.default_to_nil {
            (
                format!("Use `ENV.fetch({key_src}, nil)` instead of `ENV[{key_src}]`."),
                format!("ENV.fetch({key_src}, nil)"),
            )
        } else {
            (
                format!("Use `ENV.fetch({key_src})` instead of `ENV[{key_src}]`."),
                format!("ENV.fetch({key_src})"),
            )
        };
        let (begin, end) = send_range(call);
        self.offenses.push(super::util::offense(
            COP_NAME,
            Severity::Convention,
            msg,
            begin,
            end,
            Some(vec![Edit {
                begin,
                end,
                replacement: code.into_bytes(),
                replacement_json: None,
            }]),
        ));
    }

    /// `allowed_var?`: a `str` key listed in `AllowedVariables`.
    fn allowed_var(&self, key: &Node<'_>) -> bool {
        let s = self.sexp(key);
        if self.eq.transcoded
            && (s.starts_with(b"(str ") || s.starts_with(b"(str?raw"))
            && let Some(n) = key.as_string_node()
            && !(n.content_loc().as_slice().is_ascii() && n.unescaped().is_ascii())
        {
            return self
                .transcoded_value(&n)
                .is_some_and(|value| self.cfg.allowed.iter().any(|a| *a == value));
        }
        let Some(rest) = s.strip_prefix(b"(str ") else {
            return false;
        };
        let Some(colon) = rest.iter().position(|&b| b == b':') else {
            return false;
        };
        let Some(len) = std::str::from_utf8(&rest[..colon])
            .ok()
            .and_then(|n| n.parse::<usize>().ok())
        else {
            return false;
        };
        let value = &rest[colon + 1..];
        // A plain `str` is `(str N:value)`: nothing follows the value.
        if value.len() != len + 1 {
            return false;
        }
        let value = &value[..len];
        // A non-ASCII binary (ASCII-8BIT) string never equals a UTF-8 one.
        // Parser (not Prism's translation) gives a literal with a non-ASCII
        // `\u` escape (Prism's `forced_utf8`) a UTF-8 value even there.
        if !value.is_ascii()
            && self.file.source.encoding().is_binary()
            && !(self.file.config.parser_engine() == "parser_whitequark"
                && key
                    .as_string_node()
                    .is_some_and(|n| n.is_forced_utf8_encoding()))
        {
            return false;
        }
        self.cfg.allowed.iter().any(|a| a == value)
    }

    /// A non-ASCII string literal's `value` in a file Parser transcodes to
    /// UTF-8: literal characters are re-encoded, escaped bytes (`"\xE9"`)
    /// are kept as they are. Reparsing the literal's UTF-8 source (CRLF as
    /// LF, as Parser's buffer holds it) gives exactly that.
    fn transcoded_value(&self, n: &ruby_prism::StringNode<'_>) -> Option<Vec<u8>> {
        let src = &self.file.source;
        let content = n.content_loc();
        let opening = n.opening_loc();
        let end = n.closing_loc().map_or(content.end(), |l| l.end()) as usize;
        let text = match opening {
            Some(o) if o.as_slice().starts_with(b"<<") => format!(
                "{}\n{}",
                src.text(o.start() as usize, o.end() as usize),
                src.text(content.start() as usize, end)
            ),
            Some(o) => src.text(o.start() as usize, end).into_owned(),
            None => src.text(content.start() as usize, end).into_owned(),
        };
        let parse = ruby_prism::parse(text.as_bytes());
        let program = parse.node().as_program_node()?;
        let stmt = program.statements().body().iter().next()?;
        Some(stmt.as_string_node()?.unescaped().to_vec())
    }

    fn allowable_use(&self, call: &CallNode<'pr>, node: &[u8], children: &[Vec<u8>; 2]) -> bool {
        let parent = self.parent(call);
        self.used_as_flag(&parent, node, children)
            || message_chained_with_dot(&parent, node)
            || assigned(&parent, node)
            || or_lhs(&parent, node)
    }

    /// The node's Parser parent; the node is the top of the stack.
    fn parent(&self, call: &CallNode<'pr>) -> Parent {
        if literal_block(call).is_some() {
            return Parent::Other;
        }
        let n = self.stack.len();
        let me = &self.stack[n - 1];
        let Some(p) = n.checked_sub(2).map(|i| &self.stack[i]) else {
            return Parent::Root;
        };
        let pp = n.checked_sub(3).map(|i| &self.stack[i]);
        if p.as_arguments_node().is_some() {
            let Some(pp) = pp else { return Parent::Other };
            if let Some(c) = pp.as_call_node() {
                let in_match_write = n
                    .checked_sub(4)
                    .and_then(|i| self.stack[i].as_match_write_node())
                    .is_some_and(|m| same(&m.call().as_node(), pp));
                if in_match_write {
                    return Parent::Other;
                }
                return self.send_parent(&c);
            }
            return self.write_lhs_parent(pp).unwrap_or(Parent::Other);
        }
        if let Some(c) = p.as_call_node() {
            // The node is its receiver.
            return self.send_parent(&c);
        }
        if let Some(t) = p.as_call_target_node() {
            // `recv.m` as a `masgn`/`for`/`rescue` target: a Parser `send`
            // of `m=` with the target's dot and no `loc.operator`.
            let op = t.call_operator_loc().as_slice();
            return Parent::Send {
                csend: op == b"&.",
                name: t.name().as_slice().to_vec(),
                prefix_bang: false,
                receiver: Some(self.sexp(&t.receiver())),
                dot: op == b"." || op == b"&.",
                setter: false,
            };
        }
        if let Some(lhs) = self.write_lhs_parent(p) {
            // The node is the receiver of an `Index*Write`/`Call*Write`
            // lhs, or the value of a write.
            if self.write_receiver(p).is_some_and(|r| same(&r, me)) {
                return lhs;
            }
        }
        if let Some(asgn) = self.write_value_parent(p) {
            return asgn;
        }
        if p.as_constant_path_target_node().is_some() {
            return Parent::Asgn(Some(self.sexp(me)));
        }
        if let Some(cp) = p.as_constant_path_node() {
            let is_target = pp.is_some_and(|pp| {
                let t = if let Some(w) = pp.as_constant_path_write_node() {
                    Some(w.target())
                } else if let Some(w) = pp.as_constant_path_or_write_node() {
                    Some(w.target())
                } else if let Some(w) = pp.as_constant_path_and_write_node() {
                    Some(w.target())
                } else {
                    pp.as_constant_path_operator_write_node()
                        .map(|w| w.target())
                };
                t.is_some_and(|t| same(&t.as_node(), &cp.as_node()))
            });
            return if is_target {
                Parent::Asgn(Some(self.sexp(me)))
            } else {
                Parent::Other
            };
        }
        if let Some(o) = p.as_or_node() {
            let grand_or = pp.is_some_and(|pp| pp.as_or_node().is_some());
            return Parent::Or(self.sexp(&o.left()), grand_or);
        }
        let single_top = p.as_statements_node().is_some_and(|s| s.body().len() == 1)
            && pp.is_some_and(|pp| pp.as_program_node().is_some());
        if single_top {
            return Parent::Root;
        }
        Parent::Other
    }

    fn send_parent(&self, c: &CallNode<'_>) -> Parent {
        Parent::Send {
            csend: c.is_safe_navigation(),
            name: c.name().as_slice().to_vec(),
            prefix_bang: c.receiver().is_some()
                && c.name().as_slice() == b"!"
                && loc_is(c.message_loc(), b"!"),
            receiver: c.receiver().map(|r| self.sexp(&r)),
            dot: loc_is(c.call_operator_loc(), b".") || loc_is(c.call_operator_loc(), b"&."),
            setter: c.equal_loc().is_some(),
        }
    }

    fn write_receiver(&self, p: &Node<'pr>) -> Option<Node<'pr>> {
        if let Some(w) = p.as_index_or_write_node() {
            w.receiver()
        } else if let Some(w) = p.as_index_and_write_node() {
            w.receiver()
        } else if let Some(w) = p.as_index_operator_write_node() {
            w.receiver()
        } else if let Some(w) = p.as_call_or_write_node() {
            w.receiver()
        } else if let Some(w) = p.as_call_and_write_node() {
            w.receiver()
        } else if let Some(w) = p.as_call_operator_write_node() {
            w.receiver()
        } else {
            None
        }
    }

    /// The synthetic Parser `send` that is the lhs of an `Index*Write` or
    /// `Call*Write` node (the parent of its receiver and index arguments).
    fn write_lhs_parent(&self, p: &Node<'pr>) -> Option<Parent> {
        let (recv, op, name) = if let Some(w) = p.as_index_or_write_node() {
            (w.receiver(), w.call_operator_loc(), b"[]".to_vec())
        } else if let Some(w) = p.as_index_and_write_node() {
            (w.receiver(), w.call_operator_loc(), b"[]".to_vec())
        } else if let Some(w) = p.as_index_operator_write_node() {
            (w.receiver(), w.call_operator_loc(), b"[]".to_vec())
        } else if let Some(w) = p.as_call_or_write_node() {
            (
                w.receiver(),
                w.call_operator_loc(),
                w.read_name().as_slice().to_vec(),
            )
        } else if let Some(w) = p.as_call_and_write_node() {
            (
                w.receiver(),
                w.call_operator_loc(),
                w.read_name().as_slice().to_vec(),
            )
        } else {
            let w = p.as_call_operator_write_node()?;
            (
                w.receiver(),
                w.call_operator_loc(),
                w.read_name().as_slice().to_vec(),
            )
        };
        let op = op.map(|l| l.as_slice());
        Some(Parent::Send {
            csend: op == Some(b"&."),
            name,
            prefix_bang: false,
            receiver: recv.map(|r| self.sexp(&r)),
            dot: op == Some(b".") || op == Some(b"&."),
            setter: false,
        })
    }

    /// The lhs of a shorthand assignment written as an `Index*Write` or
    /// `Call*Write` node, serialized.
    fn write_lhs_sexp(&self, p: &Node<'pr>) -> Option<Vec<u8>> {
        macro_rules! index {
            ($w:expr) => {{
                let w = $w;
                let args = parser_args(w.arguments(), w.block().map(|b| b.as_node()));
                let csend = loc_is(w.call_operator_loc(), b"&.");
                Some(self.send_sexp(csend, w.receiver(), b"[]", &args))
            }};
        }
        macro_rules! call {
            ($w:expr) => {{
                let w = $w;
                let csend = loc_is(w.call_operator_loc(), b"&.");
                Some(self.send_sexp(csend, w.receiver(), w.read_name().as_slice(), &[]))
            }};
        }
        if let Some(w) = p.as_index_or_write_node() {
            index!(w)
        } else if let Some(w) = p.as_index_and_write_node() {
            index!(w)
        } else if let Some(w) = p.as_index_operator_write_node() {
            index!(w)
        } else if let Some(w) = p.as_call_or_write_node() {
            call!(w)
        } else if let Some(w) = p.as_call_and_write_node() {
            call!(w)
        } else if let Some(w) = p.as_call_operator_write_node() {
            call!(w)
        } else {
            None
        }
    }

    /// The Parser parent of a write's value, when that is an `assignment?`
    /// node (the node is the value: the receiver case is handled before).
    fn write_value_parent(&self, p: &Node<'pr>) -> Option<Parent> {
        if let Some(lhs) = self.write_lhs_sexp(p) {
            return Some(Parent::Asgn(Some(lhs)));
        }
        if let Some(w) = p.as_constant_path_write_node() {
            // `(casgn scope :Name value)`: the lhs is the scope.
            return Some(Parent::Asgn(w.target().parent().map(|s| self.sexp(&s))));
        }
        let asgn = p.as_local_variable_write_node().is_some()
            || p.as_instance_variable_write_node().is_some()
            || p.as_class_variable_write_node().is_some()
            || p.as_global_variable_write_node().is_some()
            || p.as_constant_write_node().is_some()
            || p.as_multi_write_node().is_some()
            || p.as_local_variable_or_write_node().is_some()
            || p.as_local_variable_and_write_node().is_some()
            || p.as_local_variable_operator_write_node().is_some()
            || p.as_instance_variable_or_write_node().is_some()
            || p.as_instance_variable_and_write_node().is_some()
            || p.as_instance_variable_operator_write_node().is_some()
            || p.as_class_variable_or_write_node().is_some()
            || p.as_class_variable_and_write_node().is_some()
            || p.as_class_variable_operator_write_node().is_some()
            || p.as_global_variable_or_write_node().is_some()
            || p.as_global_variable_and_write_node().is_some()
            || p.as_global_variable_operator_write_node().is_some()
            || p.as_constant_or_write_node().is_some()
            || p.as_constant_and_write_node().is_some()
            || p.as_constant_operator_write_node().is_some()
            || p.as_constant_path_or_write_node().is_some()
            || p.as_constant_path_and_write_node().is_some()
            || p.as_constant_path_operator_write_node().is_some();
        // Their lhs is a symbol or an assignment node, never the `send`.
        asgn.then_some(Parent::Asgn(None))
    }

    /// `used_as_flag?`.
    fn used_as_flag(&self, parent: &Parent, node: &[u8], children: &[Vec<u8>; 2]) -> bool {
        if matches!(parent, Parent::Root) {
            return false;
        }
        if self.used_if_condition_in_body(node, children) {
            return true;
        }
        match parent {
            Parent::Send {
                csend: false,
                name,
                prefix_bang,
                ..
            } => *prefix_bang || comparison(name),
            _ => false,
        }
    }

    /// `used_if_condition_in_body?`.
    fn used_if_condition_in_body(&self, node: &[u8], children: &[Vec<u8>; 2]) -> bool {
        let n = self.stack.len();
        let mut condition = None;
        for i in (0..n - 1).rev() {
            let a = &self.stack[i];
            let pred = if let Some(f) = a.as_if_node() {
                f.predicate()
            } else if let Some(u) = a.as_unless_node() {
                u.predicate()
            } else {
                continue;
            };
            let guard = i > 0
                && self.stack[i - 1]
                    .as_in_node()
                    .is_some_and(|inn| same(&inn.pattern(), a));
            if guard {
                continue;
            }
            condition = Some(pred);
            break;
        }
        let Some(condition) = condition else {
            return false;
        };
        let send = condition
            .as_call_node()
            .filter(|c| !c.is_safe_navigation() && literal_block(c).is_none())
            .filter(|c| !(self.eq.fold_signed_numeric && super::util::signed_numeric(c).is_some()))
            // `/re/ =~ x` with a static regexp is Parser's `match_with_lvasgn`,
            // not a `send`.
            .filter(|c| {
                !(c.name().as_slice() == b"=~"
                    && c.call_operator_loc().is_none()
                    && c.receiver().is_some_and(|r| {
                        super::util::static_regexp(&r, self.cfg.legacy_static_regexp)
                    }))
            });
        if let Some(c) = &send {
            let mut kids: Vec<Vec<u8>> = c.receiver().iter().map(|r| self.sexp(r)).collect();
            kids.extend(
                parser_args(c.arguments(), c.block())
                    .iter()
                    .map(|a| self.sexp(a)),
            );
            if kids[..] == children[..] {
                return true;
            }
            let name = c.name().as_slice();
            // `used_in_condition?`.
            if !comparison(name) && name.ends_with(b"=") {
                // `partial_matched?`: `node.child_nodes == node.child_nodes &
                // condition.child_nodes` (`&` drops duplicates).
                if children[0] != children[1] && children.iter().all(|k| kids.contains(k)) {
                    return true;
                }
            }
            if !comparison(name) && !name.ends_with(b"?") {
                return false;
            }
            return kids.iter().any(|k| k[..] == node[..]);
        }
        self.child_sexps(&condition)
            .iter()
            .any(|k| k[..] == node[..])
    }

    /// The Parser `child_nodes` of `node`, serialized, for the node kinds
    /// whose children can be a `send` (others yield none).
    fn child_sexps(&self, node: &Node<'pr>) -> Vec<Vec<u8>> {
        let mut v: Vec<Node<'pr>> = vec![];
        let mut extra: Vec<Vec<u8>> = vec![];
        let single = |s: Option<Node<'pr>>, v: &mut Vec<Node<'pr>>| {
            if let Some(s) = s {
                match s.as_statements_node() {
                    Some(st) if st.body().len() == 1 => v.extend(st.body().iter()),
                    Some(_) => {}
                    None => v.push(s),
                }
            }
        };
        if let Some(c) = node.as_call_node() {
            match literal_block(&c) {
                Some(b) => {
                    // `(block send args body)`.
                    extra.push(self.call_sexp(&c));
                    let body = b.body().filter(|b| b.as_statements_node().is_some());
                    single(body, &mut v);
                }
                None => {
                    v.extend(c.receiver());
                    v.extend(parser_args(c.arguments(), c.block()));
                }
            }
        } else if let Some(l) = node.as_lambda_node() {
            let body = l.body().filter(|b| b.as_statements_node().is_some());
            single(body, &mut v);
        } else if let Some(a) = node.as_and_node() {
            v.push(a.left());
            v.push(a.right());
        } else if let Some(o) = node.as_or_node() {
            v.push(o.left());
            v.push(o.right());
        } else if let Some(p) = node.as_parentheses_node() {
            if let Some(b) = p.body() {
                match b.as_statements_node() {
                    Some(s) => v.extend(s.body().iter()),
                    None => v.push(b),
                }
            }
        } else if let Some(b) = node.as_begin_node() {
            // `(kwbegin stmt...)`; with `rescue`/`ensure` its child is the
            // `rescue`/`ensure` node instead, never a send.
            let plain = b.rescue_clause().is_none() && b.ensure_clause().is_none();
            if let Some(s) = b.statements().filter(|_| plain) {
                v.extend(s.body().iter());
            }
        } else if let Some(w) = node.as_constant_path_write_node() {
            v.extend(w.target().parent());
            v.push(w.value());
        } else if let Some(lhs) = self.write_lhs_sexp(node) {
            extra.push(lhs);
            if let Some(w) = node.as_index_or_write_node() {
                v.push(w.value());
            } else if let Some(w) = node.as_index_and_write_node() {
                v.push(w.value());
            } else if let Some(w) = node.as_index_operator_write_node() {
                v.push(w.value());
            } else if let Some(w) = node.as_call_or_write_node() {
                v.push(w.value());
            } else if let Some(w) = node.as_call_and_write_node() {
                v.push(w.value());
            } else if let Some(w) = node.as_call_operator_write_node() {
                v.push(w.value());
            }
        } else if let Some(value) = write_value(node) {
            v.push(value);
        } else if let Some(s) = node.as_super_node() {
            v.extend(parser_args(s.arguments(), s.block()));
        } else if let Some(y) = node.as_yield_node() {
            v.extend(y.arguments().iter().flat_map(|a| a.arguments().iter()));
        } else if let Some(d) = node.as_defined_node() {
            v.push(d.value());
        } else if let Some(m) = node.as_match_predicate_node() {
            v.push(m.value());
        } else if let Some(m) = node.as_match_required_node() {
            v.push(m.value());
        } else if let Some(m) = node.as_match_write_node() {
            v.extend(
                m.call()
                    .arguments()
                    .iter()
                    .flat_map(|a| a.arguments().iter()),
            );
        } else if let Some(f) = node.as_flip_flop_node() {
            v.extend(f.left());
            v.extend(f.right());
        } else if let Some(r) = node.as_range_node() {
            v.extend(r.left());
            v.extend(r.right());
        } else if let Some(f) = node.as_if_node() {
            v.push(f.predicate());
            single(f.statements().map(|s| s.as_node()), &mut v);
            if let Some(e) = f.subsequent() {
                match e.as_else_node() {
                    Some(e) => single(e.statements().map(|s| s.as_node()), &mut v),
                    None => v.push(e),
                }
            }
        } else if let Some(u) = node.as_unless_node() {
            v.push(u.predicate());
            single(u.statements().map(|s| s.as_node()), &mut v);
            if let Some(e) = u.else_clause() {
                single(e.statements().map(|s| s.as_node()), &mut v);
            }
        } else if let Some(a) = node.as_array_node() {
            v.extend(a.elements().iter());
        } else if let Some(r) = node.as_rescue_modifier_node() {
            v.push(r.expression());
        } else if let Some(c) = node.as_case_node() {
            // `(case subject when... else_body)`: the `when`s are never a send.
            v.extend(c.predicate());
            if let Some(e) = c.else_clause() {
                single(e.statements().map(|s| s.as_node()), &mut v);
            }
        } else if let Some(c) = node.as_case_match_node() {
            v.extend(c.predicate());
            if let Some(e) = c.else_clause() {
                single(e.statements().map(|s| s.as_node()), &mut v);
            }
        } else if let Some(w) = node.as_while_node() {
            v.push(w.predicate());
            single(w.statements().map(|s| s.as_node()), &mut v);
        } else if let Some(u) = node.as_until_node() {
            v.push(u.predicate());
            single(u.statements().map(|s| s.as_node()), &mut v);
        }
        extra.extend(v.iter().map(|n| self.sexp(n)));
        extra
    }
}

/// The value of a variable/constant/multiple assignment (whose other Parser
/// children are never a `send`).
fn write_value<'pr>(p: &Node<'pr>) -> Option<Node<'pr>> {
    macro_rules! try_value {
        ($($m:ident),*) => {
            $(if let Some(w) = p.$m() { return Some(w.value()); })*
        };
    }
    try_value!(
        as_local_variable_write_node,
        as_instance_variable_write_node,
        as_class_variable_write_node,
        as_global_variable_write_node,
        as_constant_write_node,
        as_multi_write_node,
        as_local_variable_or_write_node,
        as_local_variable_and_write_node,
        as_local_variable_operator_write_node,
        as_instance_variable_or_write_node,
        as_instance_variable_and_write_node,
        as_instance_variable_operator_write_node,
        as_class_variable_or_write_node,
        as_class_variable_and_write_node,
        as_class_variable_operator_write_node,
        as_global_variable_or_write_node,
        as_global_variable_and_write_node,
        as_global_variable_operator_write_node,
        as_constant_or_write_node,
        as_constant_and_write_node,
        as_constant_operator_write_node,
        as_constant_path_or_write_node,
        as_constant_path_and_write_node,
        as_constant_path_operator_write_node
    );
    None
}

/// `message_chained_with_dot?`.
fn message_chained_with_dot(parent: &Parent, node: &[u8]) -> bool {
    match parent {
        Parent::Send { receiver, dot, .. } => {
            receiver.as_deref().is_some_and(|r| r == node) && *dot
        }
        _ => false,
    }
}

/// `assigned?`: the parent is `assignment?` and its first child `==` node.
fn assigned(parent: &Parent, node: &[u8]) -> bool {
    match parent {
        Parent::Send {
            receiver, setter, ..
        } => *setter && receiver.as_deref().is_some_and(|r| r == node),
        Parent::Asgn(lhs) => lhs.as_deref().is_some_and(|l| l == node),
        _ => false,
    }
}

/// `or_lhs?`.
fn or_lhs(parent: &Parent, node: &[u8]) -> bool {
    match parent {
        Parent::Or(lhs, grand_or) => lhs[..] == node[..] || *grand_or,
        _ => false,
    }
}

impl<'pr> Visit<'pr> for Walker<'_, '_, 'pr> {
    fn visit_branch_node_enter(&mut self, node: Node<'pr>) {
        self.stack.push(node);
    }

    fn visit_branch_node_leave(&mut self) {
        self.stack.pop();
    }

    fn visit_leaf_node_enter(&mut self, node: Node<'pr>) {
        self.stack.push(node);
    }

    fn visit_leaf_node_leave(&mut self) {
        self.stack.pop();
    }

    fn visit_call_node(&mut self, node: &CallNode<'pr>) {
        let pushed = self.enter(node.as_node());
        self.check(node);
        ruby_prism::visit_call_node(self, node);
        self.leave(pushed);
    }

    fn visit_arguments_node(&mut self, node: &ruby_prism::ArgumentsNode<'pr>) {
        let pushed = self.enter(node.as_node());
        ruby_prism::visit_arguments_node(self, node);
        self.leave(pushed);
    }

    fn visit_statements_node(&mut self, node: &ruby_prism::StatementsNode<'pr>) {
        let pushed = self.enter(node.as_node());
        ruby_prism::visit_statements_node(self, node);
        self.leave(pushed);
    }

    fn visit_else_node(&mut self, node: &ruby_prism::ElseNode<'pr>) {
        let pushed = self.enter(node.as_node());
        ruby_prism::visit_else_node(self, node);
        self.leave(pushed);
    }

    fn visit_constant_path_node(&mut self, node: &ruby_prism::ConstantPathNode<'pr>) {
        let pushed = self.enter(node.as_node());
        ruby_prism::visit_constant_path_node(self, node);
        self.leave(pushed);
    }
}

impl<'pr> Walker<'_, '_, 'pr> {
    /// Pushes a node the generated visitor reached through a typed field
    /// (without `visit_branch_node_enter`), so the stack holds every
    /// ancestor.
    fn enter(&mut self, node: Node<'pr>) -> bool {
        if self.stack.last().is_some_and(|t| {
            same(t, &node) && std::mem::discriminant(t) == std::mem::discriminant(&node)
        }) {
            return false;
        }
        self.stack.push(node);
        true
    }

    fn leave(&mut self, pushed: bool) {
        if pushed {
            self.stack.pop();
        }
    }
}
