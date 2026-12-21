//! Whether the Parser gem accepts a file at a target Ruby below 3.3, decided
//! from Prism's tree (DECISIONS.md, 2026-11-19: Lint/Syntax for
//! TargetRubyVersion below 3.3, option A).
//!
//! Upstream parses targets below 3.3 with the Parser gem's grammar for that
//! version. Its offenses for a file that grammar rejects can only come from
//! the Parser gem, so such files still go to the bridge. This module only
//! finds the files it accepts: a file Prism parses cleanly at Ruby 3.3 (the
//! oldest grammar Prism has) that uses no syntax newer than the target.
//! Anything it is not sure of sends the file to the bridge, which only costs
//! time.
//!
//! Only targets 2.7 to 3.2 are decided: older grammars differ from Ruby 3.3
//! in their lexer states as well (`@version < 25` and the like in Parser's
//! lexer), not only in which constructs exist.

use ruby_prism::Node;

/// The oldest target decided here, as `major * 10 + minor`.
pub(super) const OLDEST: u32 = 27;

/// The target (`major * 10 + minor`) of a `TargetRubyVersion`.
pub(super) fn target(version: f64) -> u32 {
    (version * 10.0).round() as u32
}

/// The oldest Parser grammar (`major * 10 + minor`) that accepts the syntax
/// in `node`'s tree, as far as the tree tells; or why it can't tell.
pub(super) fn required(node: &Node<'_>, source: &[u8]) -> Result<u32, &'static str> {
    let mut v = Needs {
        source,
        min: OLDEST,
        doubt: None,
        numbered_reads: vec![],
    };
    ruby_prism::Visit::visit(&mut v, node);
    if let Some(why) = v.doubt {
        return Err(why);
    }
    if let Some(why) = escape_doubt(source) {
        return Err(why);
    }
    // `_1 -x`, `_1 [x]`, ...: an operator after a space, before something
    // that isn't a space, can start an argument of `_1` as a command.
    if v.numbered_reads.iter().any(|&end| {
        let rest = &source[end..];
        let spaces = rest
            .iter()
            .take_while(|&&b| b == b' ' || b == b'\t')
            .count();
        spaces > 0
            && rest
                .get(spaces)
                .is_some_and(|b| b"*&-+[:/%<?!~^|".contains(b))
            && rest
                .get(spaces + 1)
                .is_some_and(|b| !b.is_ascii_whitespace())
    }) {
        v.need(32);
    }
    Ok(v.min)
}

struct Needs<'a> {
    source: &'a [u8],
    min: u32,
    doubt: Option<&'static str>,
    /// Where each read of a numbered parameter ends.
    numbered_reads: Vec<usize>,
}

impl Needs<'_> {
    fn need(&mut self, version: u32) {
        self.min = self.min.max(version);
    }

    /// Whether only spaces and tabs precede `offset` on its line.
    fn starts_line(&self, offset: usize) -> bool {
        self.source[..offset]
            .iter()
            .rev()
            .take_while(|&&b| b != b'\n')
            .all(|&b| b == b' ' || b == b'\t')
    }

    fn check(&mut self, node: &Node<'_>) {
        match node {
            // Endless methods (3.0); with a command for a body (3.1).
            Node::DefNode { .. } => {
                let def = node.as_def_node().unwrap();
                if def.equal_loc().is_some() {
                    self.need(30);
                    if def.body().is_some_and(|b| command_call(&b)) {
                        self.need(31);
                    }
                    // `def f = not x`: no grammar of Parser's has it.
                    if def.body().is_some_and(|b| {
                        b.as_statements_node()
                            .and_then(|s| s.body().iter().next())
                            .and_then(|n| n.as_call_node())
                            .is_some_and(|c| {
                                c.message_loc().is_some_and(|m| m.as_slice() == b"not")
                            })
                    }) {
                        self.doubt = Some("an endless method whose body is `not`");
                    }
                }
                // `def f(a, ...)` (3.0); `def f ...` (3.1).
                if let Some(p) = def.parameters()
                    && p.keyword_rest()
                        .is_some_and(|k| k.as_forwarding_parameter_node().is_some())
                {
                    if p.requireds().iter().next().is_some()
                        || p.optionals().iter().next().is_some()
                        || p.rest().is_some()
                        || p.posts().iter().next().is_some()
                    {
                        self.need(30);
                    }
                    if def.lparen_loc().is_none() {
                        self.need(31);
                    }
                }
                // `def (expr).f`: Parser refuses literals ("cannot define a
                // singleton method for a literal"); be sure of anything
                // but a variable, a constant or a call.
                if let Some(r) = def.receiver()
                    && !matches!(
                        r,
                        Node::SelfNode { .. }
                            | Node::LocalVariableReadNode { .. }
                            | Node::InstanceVariableReadNode { .. }
                            | Node::ClassVariableReadNode { .. }
                            | Node::GlobalVariableReadNode { .. }
                            | Node::ConstantReadNode { .. }
                            | Node::ConstantPathNode { .. }
                            | Node::CallNode { .. }
                    )
                {
                    self.doubt = Some("a singleton method on an expression");
                }
            }
            Node::CallNode { .. } => {
                let call = node.as_call_node().unwrap();
                // `Foo::Bar { }`: a call to `Bar` with a block for Prism, an
                // error for Parser.
                if call.block().is_some()
                    && call.opening_loc().is_none()
                    && call.arguments().is_none()
                    && call
                        .call_operator_loc()
                        .is_some_and(|l| l.as_slice() == b"::")
                    && call
                        .name()
                        .as_slice()
                        .first()
                        .is_some_and(u8::is_ascii_uppercase)
                {
                    self.doubt = Some("a constant-like call with a block");
                }
                // `p (1; 2), 3`, `a.b (;)`, `a.b (x;)`: Parser takes only
                // one statement, with no separator, in the parentheses of a
                // command's first argument.
                if call.opening_loc().is_none()
                    && let Some(args) = call.arguments()
                    && let Some(first) = args.arguments().iter().next()
                    && let Some(paren) = first.as_parentheses_node()
                    && (paren.body().is_none_or(|b| {
                        b.as_statements_node()
                            .is_none_or(|s| s.body().iter().count() != 1)
                    }) || paren
                        .location()
                        .as_slice()
                        .iter()
                        .any(|&b| b == b';' || b == b'\n'))
                {
                    self.doubt = Some("a command whose first argument is parenthesised statements");
                }
            }
            // `/#{"x"}?/`: Parser compiles a regexp whose parts are all
            // literal; be sure of any interpolation of a literal.
            Node::InterpolatedRegularExpressionNode { .. } => {
                let r = node.as_interpolated_regular_expression_node().unwrap();
                if only_literals(r.parts().iter()) {
                    self.doubt = Some("a regexp interpolating only literals");
                }
            }
            // The same regexp as a condition (`if /#{"("}/`).
            Node::InterpolatedMatchLastLineNode { .. } => {
                let r = node.as_interpolated_match_last_line_node().unwrap();
                if only_literals(r.parts().iter()) {
                    self.doubt = Some("a regexp interpolating only literals");
                }
            }
            // `_1 **2`: before 3.2 the lexer reads `_1` as a method name
            // there, so the operator starts an argument.
            Node::LocalVariableReadNode { .. } => {
                let name = node.as_local_variable_read_node().unwrap().name();
                let name = name.as_slice();
                if self.min < 32
                    && name.len() == 2
                    && name[0] == b'_'
                    && (b'1'..=b'9').contains(&name[1])
                {
                    self.numbered_reads.push(node.location().end() as usize);
                }
            }
            // `expr => pattern` (3.0); `expr in pattern` (2.7, a boolean
            // since 3.0, which Parser doesn't tell apart). Without
            // brackets or braces around the pattern (3.1).
            Node::MatchRequiredNode { .. } => {
                let m = node.as_match_required_node().unwrap();
                self.need(30);
                if bare_pattern(&m.pattern()) {
                    self.need(31);
                }
            }
            Node::MatchPredicateNode { .. } => {
                let m = node.as_match_predicate_node().unwrap();
                if bare_pattern(&m.pattern()) {
                    self.need(31);
                }
            }
            Node::FindPatternNode { .. } => self.need(30),
            // `^(expr)` and `^@ivar` (3.1).
            Node::PinnedExpressionNode { .. } => self.need(31),
            Node::PinnedVariableNode { .. } => {
                let p = node.as_pinned_variable_node().unwrap();
                if p.variable().as_local_variable_read_node().is_none() {
                    self.need(31);
                }
            }
            // `{x:}` (3.1).
            Node::ImplicitNode { .. } => self.need(31),
            // `def f(&)`, `g(&)` (3.1).
            Node::BlockParameterNode { .. } => {
                if node.as_block_parameter_node().unwrap().name().is_none() {
                    self.need(31);
                }
            }
            Node::BlockArgumentNode { .. } => {
                if node
                    .as_block_argument_node()
                    .unwrap()
                    .expression()
                    .is_none()
                {
                    self.need(31);
                }
            }
            // `g(*)`, `g(**)` (3.2).
            Node::SplatNode { .. } => {
                if node.as_splat_node().unwrap().expression().is_none() {
                    self.need(32);
                }
            }
            Node::AssocSplatNode { .. } => {
                if node.as_assoc_splat_node().unwrap().value().is_none() {
                    self.need(32);
                }
            }
            // `foo\n  && bar` (Ruby 4.0; Prism at 3.3 rejects it, but be
            // sure).
            Node::AndNode { .. } => {
                let n = node.as_and_node().unwrap();
                if self.starts_line(n.operator_loc().start() as usize) {
                    self.doubt = Some("an operator that begins a line");
                }
            }
            Node::OrNode { .. } => {
                let n = node.as_or_node().unwrap();
                if self.starts_line(n.operator_loc().start() as usize) {
                    self.doubt = Some("an operator that begins a line");
                }
            }
            // Parsed differently before 3.4, which Prism at 3.3 does too;
            // be sure.
            Node::ItLocalVariableReadNode { .. } | Node::ItParametersNode { .. } => {
                self.doubt = Some("an `it` parameter");
            }
            _ => {}
        }
    }
}

/// Escapes Parser's lexer rejects and Prism accepts, anywhere in the source
/// (in a comment too, which only sends the file to the bridge): from 3.0 a
/// `\u` that isn't a Unicode escape and any `\U` (`unescape_char`), from
/// 2.7 a control character after `\c`, `\C-` or `\M-`
/// (`read_post_meta_or_ctrl_char`).
fn escape_doubt(source: &[u8]) -> Option<&'static str> {
    let mut i = 0;
    while i < source.len() {
        if source[i] != b'\\' {
            i += 1;
            continue;
        }
        let rest = &source[i + 1..];
        match rest.first() {
            Some(b'U') => return Some("a `\\U` escape"),
            Some(b'u')
                if rest.get(1) != Some(&b'{')
                    && !(rest.len() >= 5 && rest[1..5].iter().all(u8::is_ascii_hexdigit)) =>
            {
                return Some("a `\\u` that isn't a Unicode escape");
            }
            Some(b'c' | b'C' | b'M') => {
                let after = match rest.get(1) {
                    Some(b'-') => rest.get(2),
                    _ => rest.get(1),
                };
                if after.is_some_and(|&b| b <= 8 || (14..=31).contains(&b)) {
                    return Some("a control character after a meta or control escape");
                }
            }
            _ => {}
        }
        // Skip the escaped character, so `\\U` is no escape of `U`.
        i += 2;
    }
    None
}

/// Whether every interpolation among `parts` holds only string literals.
pub(super) fn only_literals<'pr>(mut parts: impl Iterator<Item = Node<'pr>>) -> bool {
    parts.all(|p| match p.as_embedded_statements_node() {
        Some(e) => e.statements().is_none_or(|s| {
            s.body().iter().all(|n| {
                matches!(
                    n,
                    Node::StringNode { .. } | Node::InterpolatedStringNode { .. }
                )
            })
        }),
        None => true,
    })
}

/// A call with arguments and no parentheses (a command).
fn command_call(node: &Node<'_>) -> bool {
    let node = match node.as_statements_node() {
        Some(s) => match s.body().iter().next() {
            Some(n) => n,
            None => return false,
        },
        None => match node.as_begin_node() {
            // `def f = x rescue y`: be sure.
            Some(_) => return true,
            None => return command_like(node),
        },
    };
    command_like(&node)
}

fn command_like(node: &Node<'_>) -> bool {
    match node {
        Node::CallNode { .. } => {
            let c = node.as_call_node().unwrap();
            c.arguments().is_some() && c.opening_loc().is_none()
        }
        Node::SuperNode { .. } => {
            let s = node.as_super_node().unwrap();
            s.arguments().is_some() && s.lparen_loc().is_none()
        }
        Node::YieldNode { .. } => {
            let y = node.as_yield_node().unwrap();
            y.arguments().is_some() && y.lparen_loc().is_none()
        }
        // `def f = not x`, `def f = x and y`, ...: be sure.
        Node::AndNode { .. } | Node::OrNode { .. } | Node::RescueModifierNode { .. } => true,
        _ => false,
    }
}

/// An array, find or hash pattern without its brackets or braces.
fn bare_pattern(node: &Node<'_>) -> bool {
    match node {
        Node::ArrayPatternNode { .. } => {
            let p = node.as_array_pattern_node().unwrap();
            p.opening_loc().is_none() && p.constant().is_none()
        }
        Node::FindPatternNode { .. } => {
            let p = node.as_find_pattern_node().unwrap();
            p.opening_loc().is_none() && p.constant().is_none()
        }
        Node::HashPatternNode { .. } => {
            let p = node.as_hash_pattern_node().unwrap();
            p.opening_loc().is_none() && p.constant().is_none()
        }
        _ => false,
    }
}

impl<'pr> ruby_prism::Visit<'pr> for Needs<'_> {
    fn visit_branch_node_enter(&mut self, node: Node<'pr>) {
        self.check(&node);
    }

    fn visit_leaf_node_enter(&mut self, node: Node<'pr>) {
        self.check(&node);
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    fn needs(src: &str) -> Result<u32, &'static str> {
        let opts = ruby_prism::Options::default()
            .version(ruby_prism::Version::CRuby3_3)
            .partial_script(true)
            .build();
        let parse = ruby_prism::parse_with_options(src.as_bytes(), &opts);
        assert!(parse.errors().next().is_none(), "{src}");
        required(&parse.node(), src.as_bytes())
    }

    #[test]
    fn versions_of_constructs() {
        assert_eq!(needs("a&.b\n"), Ok(27));
        assert_eq!(needs("def f = 1\n"), Ok(30));
        assert_eq!(needs("x => [a]\n"), Ok(30));
        assert_eq!(needs("x => a, b\n"), Ok(31));
        assert_eq!(needs("{x:}\n"), Ok(31));
        assert_eq!(needs("def f ...\n  g(...)\nend\n"), Ok(31));
        assert_eq!(needs("def f(*) = g(*)\n"), Ok(32));
        assert_eq!(needs("p { [_1 **2] }\n"), Ok(32));
    }

    #[test]
    fn constructs_parser_always_rejects() {
        for src in [
            "def ({}).foo; end\n",
            "Foo::Bar { |a| 42 }\n",
            "a.b (x;)\n",
            "def foo = not bar\n",
            "foo = /\\U/\n",
            "/#{\"\"}?/\n",
            "if /#{\"(\"}/; end\n",
        ] {
            assert!(needs(src).is_err(), "{src}");
        }
    }
}
