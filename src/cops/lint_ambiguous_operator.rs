//! `Lint/AmbiguousOperator`, matched on Prism's AST and warnings.
//!
//! Upstream (rubocop 1.92.3) reads the parser's `:ambiguous_prefix`
//! diagnostics (`foo *a`, `foo **h`, `foo &b`, `foo -1`, `foo +x`), finds the
//! node they belong to and reports the diagnostic's range (the operator),
//! correcting with `add_parentheses` on that node: `remove` of the character
//! after the selector (keyword for `super`/`yield`), `insert_before` of `(`
//! there and `insert_after` of `)` at the end of the node.
//!
//! Which node: the first `splat` or `block_pass` starting at the diagnostic
//! (its parent), or `kwsplat` (its grandparent, past the `hash`), else the
//! first `send` (not `csend`) whose first argument starts there. A
//! diagnostic is only emitted after a method name (or `yield`, `super`,
//! `defined?`, `not`) and whitespace, so every node that can match is the
//! first argument of a call without parentheses; those are collected by
//! position. Anonymous `*` and `**` are `forwarded_restarg` and a `hash` of
//! `forwarded_kwrestarg` in Parser, so only the `send` search finds them:
//! under `csend`, `super` and `yield` they give no offense. `+`/`-` first
//! arguments likewise count for `send` only. Anonymous `&` is a
//! `block_pass`.
//!
//! Which diagnostics:
//!
//! * `parser_prism` and `prism`: Prism's warnings, which both translate
//!   (`ambiguous_first_argument_plus`/`_minus`, `ambiguous_prefix_*`), read
//!   from the file's parse by message. They differ from Parser's lexer: no
//!   warning for `&:sym` when a quote or identifier character follows the
//!   `:` (Parser warns; reproduced by engine). An anonymous `&`/`*` at the
//!   very end of the file is a syntax error for Prism, so such a file never
//!   reaches the cop.
//! * `parser_whitequark`: the Parser gem's lexer rule (`expr_arg`), applied
//!   to those first arguments: the operator follows the selector after
//!   whitespace (spaces, tabs, `\v`, `\f`, `\r`, backslash-newline), and is
//!   not the start of a longer operator token (`-=`, `->`, `&&`, `&.`, an
//!   operator followed by whitespace). A method name that is a local
//!   variable never takes command arguments, so the lexer state is implied
//!   by the call.
//!
//! Numbered parameters under `parser_whitequark` before Ruby 3.2: Parser's
//! lexer only knows `_1` is a local once the parser has declared it, which
//! happens when an earlier `_1` of the same scope (or an enclosing block)
//! was reduced as a variable inside a block (never before Ruby 2.7). A
//! `def`, `class` or `module` inside a block is still "in a block" for
//! Parser, so a `_1` there declares it in that scope. Any assignment or
//! parameter that declares `_1` (`_1 = 0`, `|_1|`, `def m(_1)`, before Ruby
//! 2.7) is a syntax error for Prism, so such a file never reaches the cop.
//! An undeclared `_1` followed by whitespace and an ambiguous operator is a
//! command call there,
//! `(send nil :_1 (int -1))`, where Prism has the binary `_1 - 1`. Those
//! `_N` are renamed to a same-length ASCII method name that the file does
//! not contain, and the file is reparsed, so the candidates (and the call's
//! end, for the correction) come from Parser's shape. An undeclared `_1`
//! followed by whitespace and another command argument start (`[`, `::`, a
//! `%`/`/` literal, a heredoc) is a command call too: it declares nothing.

use super::nodes::{Kind, NodeIndex};
use crate::config::{Config, CopConfig};
use crate::corrector::Corrector;
use crate::offense::{Offense, Severity};
use ruby_prism::{ArgumentsNode, CallNode, Node, SuperNode, Visit, YieldNode};
use std::collections::{HashMap, HashSet};

pub const COP_NAME: &str = "Lint/AmbiguousOperator";

pub const COP: super::Cop = super::Cop {
    status: super::Status::Verified,
    native: Some(&AmbiguousOperator),
    notes: "Prism engines read Prism's warnings; parser_whitequark applies \
            Parser's lexer rule to the AST (and its numbered-parameter \
            commands before 3.2). Verified: spec corpus, 10 repo runs, default \
            repos at TargetRubyVersion 2.7 and 3.3/3.4 under each ParserEngine, \
            edge cases 2.0-4.1 (pre-3.2 `_N` in defs/classes inside blocks), \
            autocorrect a/A on repos and specs",
};

pub struct AmbiguousOperator;

#[derive(Clone, Copy, PartialEq, Eq)]
enum Engine {
    Parser,
    Prism,
}

pub struct Cfg {
    engine: Engine,
    /// `parser_whitequark` before Ruby 3.2: an undeclared `_1` takes
    /// command arguments.
    numparam_commands: bool,
    /// Ruby 2.7 and later: a `_1` read declares it (before, `_1` is a plain
    /// method name).
    numparams: bool,
}

impl super::NativeCop for AmbiguousOperator {
    fn name(&self) -> &'static str {
        COP_NAME
    }

    fn native_autocorrect(&self) -> bool {
        true
    }

    fn configure(
        &self,
        _cop_config: &CopConfig,
        config: &Config,
    ) -> Result<Box<dyn super::ConfiguredCop>, String> {
        let engine = match config.parser_engine().as_str() {
            "parser_whitequark" => Engine::Parser,
            "parser_prism" | "prism" => Engine::Prism,
            e => return Err(format!("parser engine {e}")),
        };
        let version = config.target_ruby_version();
        Ok(Box::new(Cfg {
            engine,
            numparam_commands: engine == Engine::Parser && version < 3.2,
            numparams: version >= 2.7,
        }))
    }
}

/// What a call's first argument is, in Parser's terms.
#[derive(Clone, Copy, PartialEq, Eq)]
enum Arg {
    /// `splat`, `block_pass` or `kwsplat`: found by the first search.
    Prefixed,
    /// `forwarded_restarg`, a `hash` of `forwarded_kwrestarg`, or any other
    /// node: found by the `send` search only.
    Other,
}

/// A call without parentheses and its first argument.
struct Candidate {
    /// End of the selector (`loc.selector`, or `loc.keyword`).
    selector_end: usize,
    /// End of the Parser node (without a literal block).
    node_end: usize,
    /// A `send` (not `csend`, `super` or `yield`).
    send: bool,
    arg: Arg,
    /// The operator the Parser lexer would see there.
    op: &'static str,
}

struct Collector<'a> {
    src: &'a [u8],
    found: HashMap<usize, Candidate>,
}

impl Collector<'_> {
    fn add(
        &mut self,
        selector_end: usize,
        node_end: usize,
        send: bool,
        args: Option<ArgumentsNode<'_>>,
        block: Option<Node<'_>>,
    ) {
        let first = args
            .and_then(|a| a.arguments().iter().next())
            .or_else(|| block.filter(|b| b.as_block_argument_node().is_some()));
        let Some(first) = first else { return };
        let begin = first.location().start() as usize;
        let (arg, op) = if let Some(s) = first.as_splat_node() {
            let arg = if s.expression().is_some() {
                Arg::Prefixed
            } else {
                Arg::Other
            };
            (arg, "*")
        } else if first.as_block_argument_node().is_some() {
            (Arg::Prefixed, "&")
        } else if let Some(s) = first
            .as_keyword_hash_node()
            .and_then(|h| h.elements().iter().next())
            .and_then(|e| e.as_assoc_splat_node())
        {
            let arg = if s.value().is_some() {
                Arg::Prefixed
            } else {
                Arg::Other
            };
            (arg, "**")
        } else {
            match self.src.get(begin) {
                Some(b'+') => (Arg::Other, "+"),
                Some(b'-') => (Arg::Other, "-"),
                _ => return,
            }
        };
        self.found.insert(
            begin,
            Candidate {
                selector_end,
                node_end,
                send,
                arg,
                op,
            },
        );
    }
}

impl Collector<'_> {
    /// The visit below, over the file's node index.
    fn collect(&mut self, nodes: &NodeIndex<'_>) {
        for id in nodes.ids_of_any(&[Kind::CallNode, Kind::SuperNode, Kind::YieldNode]) {
            let node = nodes.node(id);
            if let Some(node) = node.as_call_node() {
                self.on_call(&node);
            } else if let Some(node) = node.as_super_node() {
                self.on_super(&node);
            } else if let Some(node) = node.as_yield_node() {
                self.on_yield(&node);
            }
        }
    }

    fn on_call(&mut self, node: &CallNode<'_>) {
        // A receiver without a dot is an operator call (`a + -1`), after
        // which the lexer is in `expr_beg`.
        if node.opening_loc().is_none()
            && (node.receiver().is_none() || node.call_operator_loc().is_some())
            && let Some(m) = node.message_loc()
        {
            let end = super::util::send_range(node).1;
            let send = !node.is_safe_navigation();
            self.add(m.end() as usize, end, send, node.arguments(), node.block());
        }
    }

    fn on_super(&mut self, node: &SuperNode<'_>) {
        if node.lparen_loc().is_none() {
            let mut end = node.keyword_loc().end() as usize;
            if let Some(a) = node.arguments() {
                end = end.max(a.location().end() as usize);
            }
            let block = node.block();
            if let Some(b) = block
                .as_ref()
                .filter(|b| b.as_block_argument_node().is_some())
            {
                end = end.max(b.location().end() as usize);
            }
            self.add(
                node.keyword_loc().end() as usize,
                end,
                false,
                node.arguments(),
                block,
            );
        }
    }

    fn on_yield(&mut self, node: &YieldNode<'_>) {
        if node.lparen_loc().is_none() {
            let end = node.location().end() as usize;
            self.add(
                node.keyword_loc().end() as usize,
                end,
                false,
                node.arguments(),
                None,
            );
        }
    }
}

/// For a reparsed tree (`_N` command calls under `parser_whitequark`),
/// which has no node index.
impl<'pr> Visit<'pr> for Collector<'_> {
    fn visit_call_node(&mut self, node: &CallNode<'pr>) {
        self.on_call(node);
        ruby_prism::visit_call_node(self, node);
    }

    fn visit_super_node(&mut self, node: &SuperNode<'pr>) {
        self.on_super(node);
        ruby_prism::visit_super_node(self, node);
    }

    fn visit_yield_node(&mut self, node: &YieldNode<'pr>) {
        self.on_yield(node);
        ruby_prism::visit_yield_node(self, node);
    }
}

/// The index of a numbered parameter name (`_1`..`_9`).
fn numparam(name: &[u8]) -> Option<usize> {
    match name {
        [b'_', d @ b'1'..=b'9'] => Some((d - b'1') as usize),
        _ => None,
    }
}

/// Parser's `w_space+` from `at`: spaces, tabs, `\v`, `\f`, `\r` and
/// backslash-newlines. Returns the end of the run.
fn skip_w_space(src: &[u8], mut at: usize) -> usize {
    loop {
        match src.get(at..) {
            Some([b' ' | b'\t' | b'\x0b' | b'\x0c' | b'\r', ..]) => at += 1,
            Some([b'\\', b'\n', ..]) => at += 2,
            Some([b'\\', b'\r', b'\n', ..]) => at += 3,
            _ => return at,
        }
    }
}

/// How Parser's lexer (in `expr_arg`, after an identifier that is not a
/// local) reads what follows `_N` ending at `end`.
#[derive(Clone, Copy, PartialEq, Eq)]
enum After {
    /// Whitespace and an operator it warns about: a command call.
    Prefix,
    /// Whitespace and another start of a command argument: `[` (`tLBRACK`),
    /// `::` (`tCOLON3`), `%`/`/` not followed by a space or `=` (a literal),
    /// `<<` starting a heredoc.
    Command,
    /// Anything else: the parser reduces `_N` as a variable.
    Variable,
}

fn after_numparam(src: &[u8], end: usize) -> After {
    let begin = skip_w_space(src, end);
    if begin == end {
        return After::Variable;
    }
    let rest = &src[begin..];
    let op = match rest {
        [b'*', b'*', ..] => Some("**"),
        [b'*', ..] => Some("*"),
        [b'&', ..] => Some("&"),
        [b'-', ..] => Some("-"),
        [b'+', ..] => Some("+"),
        _ => None,
    };
    if let Some(op) = op {
        return if parser_warns(src, end, begin, op) {
            After::Prefix
        } else {
            After::Variable
        };
    }
    let command = match rest {
        [b'[', ..] | [b':', b':', ..] => true,
        [b'%' | b'/', c, ..] => {
            !matches!(c, b' ' | b'\t' | b'\n' | b'\r' | b'\x0b' | b'\x0c' | b'=')
        }
        [b'<', b'<', tail @ ..] => {
            let tail = match tail {
                [b'~' | b'-', t @ ..] => t,
                t => t,
            };
            matches!(tail, [c, ..] if c.is_ascii_alphabetic() || *c == b'_' || *c >= 0x80
                || matches!(c, b'"' | b'\'' | b'`'))
        }
        _ => false,
    };
    if command {
        After::Command
    } else {
        After::Variable
    }
}

/// Finds the `_N` that Parser's lexer (before Ruby 3.2) reads as a method
/// name taking command arguments, by what follows each ([`after_numparam`])
/// and whether the parser has declared it by then. Prism's lexer reads any
/// `_N` as a local (`_1 -1` is a subtraction even in a `def`), and a `_N`
/// it reads as a command call (`_1 x`) is one for Parser too: it declares
/// nothing.
///
/// Prism's visiting order is not the source order (`a if _1` visits the
/// condition first), so the occurrences are collected with their scopes
/// and resolved in source order afterwards ([`Self::commands`]).
struct NumparamScan<'a> {
    src: &'a [u8],
    /// The open scopes (`static_env`): ids, and whether each is a block.
    scopes: Vec<(usize, bool)>,
    next_scope: usize,
    occurrences: Vec<Occurrence>,
}

struct Occurrence {
    begin: usize,
    index: usize,
    /// The scopes whose locals it sees, innermost first: the blocks up to
    /// and including the nearest `def`/`class`/`module`/program scope.
    chain: Vec<usize>,
    /// Inside a block or lambda, however far out (Parser's
    /// `in_dynamic_block?`, which a `def` or `class` does not reset).
    in_block: bool,
    after: After,
}

impl NumparamScan<'_> {
    fn scoped(&mut self, dynamic: bool, f: impl FnOnce(&mut Self)) {
        self.next_scope += 1;
        self.scopes.push((self.next_scope, dynamic));
        f(self);
        self.scopes.pop();
    }

    fn occurrence(&mut self, begin: usize, end: usize, name: &[u8]) {
        let Some(index) = numparam(name) else { return };
        let mut chain = vec![];
        for &(id, dynamic) in self.scopes.iter().rev() {
            chain.push(id);
            if !dynamic {
                break;
            }
        }
        self.occurrences.push(Occurrence {
            begin,
            index,
            chain,
            in_block: self.scopes.iter().any(|(_, dynamic)| *dynamic),
            after: after_numparam(self.src, end),
        });
    }

    /// The starts of the `_N` that are command calls with an ambiguous
    /// first argument. Any other `_N` that is not a command call, inside a
    /// block however far out (`in_dynamic_block?`), declares it
    /// (`try_declare_numparam`, from Ruby 2.7) in the innermost scope, for
    /// the rest of that scope and the blocks in it.
    fn commands(mut self, numparams: bool) -> Vec<usize> {
        self.occurrences.sort_by_key(|o| o.begin);
        let mut declared: Vec<(usize, usize)> = vec![];
        let mut out = vec![];
        for o in &self.occurrences {
            let seen = declared
                .iter()
                .any(|(i, scope)| *i == o.index && o.chain.contains(scope));
            match o.after {
                After::Prefix if !seen => out.push(o.begin),
                After::Command if !seen => {}
                _ => {
                    if numparams && o.in_block {
                        declared.push((o.index, o.chain[0]));
                    }
                }
            }
        }
        out
    }
}

impl<'pr> Visit<'pr> for NumparamScan<'_> {
    fn visit_call_node(&mut self, node: &CallNode<'pr>) {
        // Outside a block, `_1` is a method call for Prism as well.
        if node.is_variable_call() {
            let loc = node.location();
            self.occurrence(
                loc.start() as usize,
                loc.end() as usize,
                node.name().as_slice(),
            );
        }
        ruby_prism::visit_call_node(self, node);
    }

    fn visit_implicit_node(&mut self, node: &ruby_prism::ImplicitNode<'pr>) {
        // `{_1:}`: Parser's `pair_label` reads the value through `accessible`.
        if let Some(call) = node.value().as_call_node()
            && call.receiver().is_none()
            && let Some(m) = call.message_loc()
        {
            self.occurrence(m.start() as usize, m.end() as usize, call.name().as_slice());
            return;
        }
        ruby_prism::visit_implicit_node(self, node);
    }

    fn visit_local_variable_read_node(&mut self, node: &ruby_prism::LocalVariableReadNode<'pr>) {
        let loc = node.location();
        self.occurrence(
            loc.start() as usize,
            loc.end() as usize,
            node.name().as_slice(),
        );
    }

    fn visit_block_node(&mut self, node: &ruby_prism::BlockNode<'pr>) {
        self.scoped(true, |s| ruby_prism::visit_block_node(s, node));
    }

    fn visit_lambda_node(&mut self, node: &ruby_prism::LambdaNode<'pr>) {
        self.scoped(true, |s| ruby_prism::visit_lambda_node(s, node));
    }

    // Parser pushes the new scope (`local_push`) after a singleton `def`'s
    // receiver, a `class`'s path and superclass and `class <<`'s object.
    fn visit_def_node(&mut self, node: &ruby_prism::DefNode<'pr>) {
        if let Some(r) = node.receiver() {
            self.visit(&r);
        }
        self.scoped(false, |s| {
            if let Some(p) = node.parameters() {
                s.visit_parameters_node(&p);
            }
            if let Some(b) = node.body() {
                s.visit(&b);
            }
        });
    }

    fn visit_class_node(&mut self, node: &ruby_prism::ClassNode<'pr>) {
        self.visit(&node.constant_path());
        if let Some(sup) = node.superclass() {
            self.visit(&sup);
        }
        self.scoped(false, |s| {
            if let Some(b) = node.body() {
                s.visit(&b);
            }
        });
    }

    fn visit_module_node(&mut self, node: &ruby_prism::ModuleNode<'pr>) {
        self.visit(&node.constant_path());
        self.scoped(false, |s| {
            if let Some(b) = node.body() {
                s.visit(&b);
            }
        });
    }

    fn visit_singleton_class_node(&mut self, node: &ruby_prism::SingletonClassNode<'pr>) {
        self.visit(&node.expression());
        self.scoped(false, |s| {
            if let Some(b) = node.body() {
                s.visit(&b);
            }
        });
    }
}

/// Prism's warning messages for the diagnostics both Prism translations map
/// to `:ambiguous_prefix`.
fn prism_prefix(message: &[u8]) -> Option<&'static str> {
    Some(match message {
        b"ambiguous `*` has been interpreted as an argument prefix" => "*",
        b"ambiguous `**` has been interpreted as an argument prefix" => "**",
        b"ambiguous `&` has been interpreted as an argument prefix" => "&",
        b"ambiguous first argument; put parentheses or a space even after `-` operator" => "-",
        b"ambiguous first argument; put parentheses or a space even after `+` operator" => "+",
        _ => return None,
    })
}

/// Parser's `w_space`: a space character or a backslash-newline.
fn whitespace_only(gap: &[u8]) -> bool {
    let mut i = 0;
    while i < gap.len() {
        match gap[i] {
            b' ' | b'\t' | b'\x0b' | b'\x0c' | b'\r' => i += 1,
            b'\\' if gap.get(i + 1) == Some(&b'\n') => i += 2,
            b'\\' if gap.get(i + 1) == Some(&b'\r') && gap.get(i + 2) == Some(&b'\n') => i += 3,
            _ => return false,
        }
    }
    !gap.is_empty()
}

/// Whether Parser's lexer warns about the operator `op` at `begin`, given
/// the call's selector ends at `selector_end`.
fn parser_warns(src: &[u8], selector_end: usize, begin: usize, op: &str) -> bool {
    if !whitespace_only(&src[selector_end..begin]) {
        return false;
    }
    // A longer match (`operator_arithmetic` followed by `=` or a space,
    // `&&`, `&.`, `->`, `**`) resolves the operator as binary instead.
    match src.get(begin + op.len()) {
        Some(b'=' | b' ' | b'\t' | b'\r' | b'\n' | b'\x0b' | b'\x0c') => false,
        Some(b'>') => op != "-",
        Some(b'&' | b'.') => op != "&",
        Some(b'*') => op != "*",
        _ => true,
    }
}

fn message(op: &str) -> String {
    let (actual, possible) = match op {
        "+" => ("positive number", "an addition"),
        "-" => ("negative number", "a subtraction"),
        "*" => ("splat", "a multiplication"),
        "&" => ("block", "a binary AND"),
        _ => ("keyword splat", "an exponent"),
    };
    format!(
        "Ambiguous {actual} operator. Parenthesize the method arguments if it's surely a \
         {actual} operator, or add a whitespace to the right of the `{op}` if it should be \
         {possible}."
    )
}

/// Every two-byte local variable and parameter name in the file, from each
/// scope's `locals`.
struct Locals(HashSet<[u8; 2]>);

impl Locals {
    fn add(&mut self, locals: ruby_prism::ConstantList<'_>) {
        for l in locals.iter() {
            if let Ok(n) = <[u8; 2]>::try_from(l.as_slice()) {
                self.0.insert(n);
            }
        }
    }
}

impl<'pr> Visit<'pr> for Locals {
    fn visit_program_node(&mut self, n: &ruby_prism::ProgramNode<'pr>) {
        self.add(n.locals());
        ruby_prism::visit_program_node(self, n);
    }
    fn visit_def_node(&mut self, n: &ruby_prism::DefNode<'pr>) {
        self.add(n.locals());
        ruby_prism::visit_def_node(self, n);
    }
    fn visit_block_node(&mut self, n: &ruby_prism::BlockNode<'pr>) {
        self.add(n.locals());
        ruby_prism::visit_block_node(self, n);
    }
    fn visit_lambda_node(&mut self, n: &ruby_prism::LambdaNode<'pr>) {
        self.add(n.locals());
        ruby_prism::visit_lambda_node(self, n);
    }
    fn visit_class_node(&mut self, n: &ruby_prism::ClassNode<'pr>) {
        self.add(n.locals());
        ruby_prism::visit_class_node(self, n);
    }
    fn visit_module_node(&mut self, n: &ruby_prism::ModuleNode<'pr>) {
        self.add(n.locals());
        ruby_prism::visit_module_node(self, n);
    }
    fn visit_singleton_class_node(&mut self, n: &ruby_prism::SingletonClassNode<'pr>) {
        self.add(n.locals());
        ruby_prism::visit_singleton_class_node(self, n);
    }
}

impl super::ConfiguredCop for Cfg {
    fn investigate(&self, file: &super::FileContext<'_>) -> Vec<Offense> {
        let src = &file.source.raw[..];
        let mut c = Collector {
            src,
            found: HashMap::new(),
        };
        let mut commands = vec![];
        if self.numparam_commands {
            let mut scan = NumparamScan {
                src,
                scopes: vec![(0, false)],
                next_scope: 0,
                occurrences: vec![],
            };
            scan.visit(&file.parse.node());
            commands = scan.commands(self.numparams);
        }
        if commands.is_empty() {
            c.collect(file.nodes());
        } else {
            // A two-byte name that is no local or parameter anywhere in the
            // file (so it still reads as a method call), in ASCII (so valid
            // in any source encoding).
            let mut locals = Locals(HashSet::new());
            locals.visit(&file.parse.node());
            let name = (b'a'..=b'z')
                .flat_map(|a| {
                    (b'a'..=b'z')
                        .chain(b'0'..=b'9')
                        .chain(*b"_")
                        .map(move |b| [a, b])
                })
                .filter(|n| !matches!(n, b"do" | b"if" | b"in" | b"or"))
                .find(|n| !locals.0.contains(n));
            if name.is_none() {
                // Hundreds of distinct two-byte locals: say so rather than
                // silently reading Prism's (non-Parser) shape.
                file.cop_error(super::CopError {
                    cop: COP_NAME,
                    line: None,
                    column: None,
                    class: "RuntimeError".into(),
                    message: "no free two-byte identifier for the numbered-parameter reparse"
                        .into(),
                });
            }
            let reparse = name.map(|name| {
                let mut renamed = src.to_vec();
                for &p in &commands {
                    renamed[p..p + 2].copy_from_slice(&name);
                }
                renamed
            });
            let reparse = reparse.as_deref().map(ruby_prism::parse);
            if let Some(reparse) = reparse.as_ref().filter(|r| r.errors().next().is_none()) {
                c.visit(&reparse.node());
            } else {
                c.collect(file.nodes());
            }
        }
        // The diagnostics, as (operator begin, prefix).
        let diagnostics: Vec<(usize, &'static str)> = match self.engine {
            Engine::Prism => file
                .parse
                .warnings()
                .filter_map(|w| {
                    let prefix = prism_prefix(w.message())?;
                    Some((w.location().start() as usize, prefix))
                })
                .collect(),
            Engine::Parser => c
                .found
                .iter()
                .filter(|(begin, cand)| parser_warns(src, cand.selector_end, **begin, cand.op))
                .map(|(begin, cand)| (*begin, cand.op))
                .collect(),
        };
        let mut seen = HashSet::new();
        let mut out = vec![];
        for (begin, prefix) in diagnostics {
            let Some(cand) = c.found.get(&begin) else {
                continue;
            };
            // `find_offense_node_by`: a `splat`/`block_pass`/`kwsplat` here,
            // else a `send` whose first argument starts with the prefix.
            let found = match cand.arg {
                Arg::Prefixed => true,
                Arg::Other => cand.send && src[begin..].starts_with(prefix.as_bytes()),
            };
            let end = begin + prefix.len();
            if !found || !seen.insert((begin, end)) {
                continue;
            }
            let mut corrector = Corrector::new(src.len());
            let s = cand.selector_end;
            let ok = corrector.remove(s, s + 1).is_ok()
                && corrector.insert_before(s, s + 1, "(").is_ok()
                && corrector
                    .insert_after(cand.node_end, cand.node_end, ")")
                    .is_ok();
            let mut o = super::util::offense(
                COP_NAME,
                Severity::Warning,
                message(prefix),
                begin,
                end,
                None,
            );
            if ok {
                o.correctable = true;
                o.corrector = Some(corrector);
            }
            out.push(o);
        }
        out
    }
}
