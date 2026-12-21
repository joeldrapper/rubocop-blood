//! `Style/MinMax`, matched directly on Prism's AST.
//!
//! Upstream (rubocop 1.92.3) runs `on_array` and `on_return` with
//! `({array return} (send [$_receiver !nil?] :min) (send [$_receiver !nil?] :max))`:
//! exactly two children, a `min` then a `max` call (plain `send`: no `&.`, no
//! arguments, no block pass, no literal block) on receivers that are equal
//! Parser nodes (`_receiver` unifies with `==`). In Prism terms:
//!
//! * A Parser `array` is an `ArrayNode` (bracketed or the implicit one on the
//!   right of `a = x, y`, `a, b = x, y`, `a.b = x, y`), and also the
//!   exception list of a `rescue` clause, which Prism keeps as
//!   `RescueNode#exceptions` (quirk: `rescue foo.min, foo.max` is an offense,
//!   corrected to `rescue foo.minmax`). Its range then runs from the first
//!   exception to the last, as Parser's bracketless `array` does.
//! * A Parser `return` with two children is a `ReturnNode` with two
//!   arguments (`return [a, b]` is a `return` of one `array`, handled as the
//!   array). `next`/`break`/`yield` with two values are not checked.
//! * The offense is the array's range, or for `return` the first argument
//!   joined with the last. The message quotes the min receiver's and the
//!   offender's `source` (CRLF as LF); the correction replaces the offender
//!   with `"#{receiver.source}.minmax"`.
//! * Receivers compare with [`ParserEq::equal`] (Parser node `==`, so
//!   `1i == 1.0i`).
//! * parser_whitequark lexes a spaced sign before a numeric literal into the
//!   literal (`- 1.min` is `(send (int -1) :min)`, receiver source `- 1`;
//!   `x(- 1.foo)` is `x(-1.foo)`), where Prism has `-@` around the whole
//!   operand; candidates holding such a sign are matched in one reparse of
//!   the source with their signs moved onto their literals
//!   ([`resolve_folded`]).

use super::nodes::{Kind, NodeIndex};
use super::util::ParserEq;
use crate::offense::{Edit, Offense, Severity};
use crate::source::SourceFile;
use ruby_prism::{CallNode, Node, Visit};

pub const COP_NAME: &str = "Style/MinMax";

/// This cop's entry ([`super::Cop`]).
pub const COP: super::Cop = super::Cop {
    status: super::Status::Ported,
    native: Some(&MinMax),
    notes: "0 diffs (offenses, -a, -A): spec corpus, 5 default repos, src repos at Ruby 2.7 (parser_whitequark) and 3.4, edge files (CRLF/BOM, tabs, multibyte, Latin-1, heredocs, comments, csend, rescue lists, literal-block receivers incl. _1/it/params/whitespace, complex `1i == 1.0i`, whitequark `- 1` folding at any depth incl. across comments, heredoc bodies and with __LINE__; one reparse per file); left Ported only for a parser_whitequark bug: with signs split by comments across nested heredocs (`[x(<<~S, - # c` + an interpolated signed array + `S` + `  1).min, ...]`) Parser drops the first array element, so upstream misses offenses native reports",
};

/// The native-cop hook ([`super::NativeCop`]).
pub struct MinMax;

impl super::NativeCop for MinMax {
    fn name(&self) -> &'static str {
        COP_NAME
    }

    fn configure(
        &self,
        _cop_config: &crate::config::CopConfig,
        _config: &crate::config::Config,
    ) -> Result<Box<dyn super::ConfiguredCop>, String> {
        Ok(Box::new(Cfg))
    }

    fn native_autocorrect(&self) -> bool {
        true
    }
}

struct Cfg;

impl super::ConfiguredCop for Cfg {
    fn investigate(&self, file: &super::FileContext<'_>) -> Vec<Offense> {
        use std::os::unix::ffi::OsStrExt;
        let whitequark = file.config.parser_engine() == "parser_whitequark";
        let enc = file.source.encoding();
        let eq = ParserEq {
            src: &file.source.raw,
            file_path: Some(file.path.as_os_str().as_bytes()),
            fold_signed_numeric: whitequark,
            legacy_static_regexp: false,
            it_blocks: crate::cops::util::parser_it_blocks(file.config),
            // `==` compares the nodes as they are after the dedent.
            stale_heredoc_hash: false,
            transcoded: !enc.is_binary() && enc.name != "UTF-8",
            numblock: true,
        };
        check(file.source, &file.parse.node(), file.nodes(), &eq)
    }
}

/// Runs the cop over one parsed file.
pub fn check(
    source: &SourceFile,
    root: &Node<'_>,
    nodes: &NodeIndex<'_>,
    eq: &ParserEq<'_>,
) -> Vec<Offense> {
    let mut v = Checker {
        eq,
        found: vec![],
        folded: vec![],
    };
    v.walk(nodes);
    let Checker {
        mut found, folded, ..
    } = v;
    if !folded.is_empty() {
        resolve_folded(root, eq, &folded, &mut found);
    }
    // `add_offense` drops a second offense at a range already reported.
    let mut offenses: Vec<Offense> = vec![];
    for m in found.into_iter().flatten() {
        if !offenses
            .iter()
            .any(|o| o.begin == m.begin && o.end == m.end)
        {
            offenses.push(offense(source, &m));
        }
    }
    offenses
}

/// A matched candidate: the offending range and the min receiver's range.
#[derive(Clone, Copy)]
struct Match {
    begin: usize,
    end: usize,
    receiver: (usize, usize),
}

/// A candidate whose elements hold signs whitequark folds, left for
/// [`resolve_folded`]: its slot in `found`, offending range, elements'
/// ranges and those signs.
struct Folded {
    slot: usize,
    begin: usize,
    end: usize,
    min: (usize, usize),
    max: (usize, usize),
    signs: Vec<(usize, usize)>,
}

struct Checker<'a> {
    eq: &'a ParserEq<'a>,
    /// Matches in visit order (`None`: a folded candidate that did not
    /// match, or one not resolved yet).
    found: Vec<Option<Match>>,
    folded: Vec<Folded>,
}

impl Checker<'_> {
    /// The old walk's `visit_array_node`, `visit_rescue_node` and
    /// `visit_return_node`, in preorder.
    fn walk(&mut self, nodes: &NodeIndex<'_>) {
        for id in nodes.ids_of_any(&[Kind::ArrayNode, Kind::RescueNode, Kind::ReturnNode]) {
            let node = nodes.node(id);
            if let Some(n) = node.as_array_node() {
                self.on_array(&n);
            } else if let Some(n) = node.as_rescue_node() {
                self.on_rescue(&n);
            } else if let Some(n) = node.as_return_node() {
                self.on_return(&n);
            }
        }
    }

    fn on_array<'pr>(&mut self, node: &ruby_prism::ArrayNode<'pr>) {
        let loc = node.location();
        let children: Vec<Node<'pr>> = node.elements().iter().collect();
        self.candidate(&children, loc.start() as usize, loc.end() as usize);
    }

    fn on_rescue<'pr>(&mut self, node: &ruby_prism::RescueNode<'pr>) {
        // Parser's `resbody` holds the exceptions as a bracketless `array`.
        let children: Vec<Node<'pr>> = node.exceptions().iter().collect();
        if let (Some(first), Some(last)) = (children.first(), children.last()) {
            let (b, e) = (
                first.location().start() as usize,
                last.location().end() as usize,
            );
            self.candidate(&children, b, e);
        }
    }

    fn on_return<'pr>(&mut self, node: &ruby_prism::ReturnNode<'pr>) {
        let children: Vec<Node<'pr>> = node
            .arguments()
            .map(|a| a.arguments().iter().collect())
            .unwrap_or_default();
        if let (Some(first), Some(last)) = (children.first(), children.last()) {
            // `argument_range`: the first child joined with the last.
            let (b, e) = (
                first.location().start() as usize,
                last.location().end() as usize,
            );
            self.candidate(&children, b, e);
        }
    }
}

/// `(send [$_receiver !nil?] <name>)`: a plain call of `name` with a
/// receiver and no Parser arguments (a `&blk` counts) and no literal block.
fn plain_send<'pr>(node: &Node<'pr>, name: &[u8]) -> Option<Node<'pr>> {
    let call: CallNode<'pr> = node.as_call_node()?;
    if call.name().as_slice() != name
        || call.is_safe_navigation()
        || call.arguments().is_some()
        || call.block().is_some()
    {
        return None;
    }
    call.receiver()
}

/// Under parser_whitequark, a sign written apart from an unsigned numeric
/// literal (`- 1.foo`, `x(+ 1)`, even across a comment or heredoc body)
/// lexes as a signed literal: whitequark reads `- 1<rest>` exactly as
/// `-1<rest>` (`- 1.foo` is `(send (int -1) :foo)`), where Prism keeps `-@`
/// around the whole operand. The sign's and the literal's offsets, if `call`
/// is such a sign (as `signed_numeric` takes it: `-`/`+` written before its
/// operand, no dot, no arguments, the operand's first token a numeric
/// literal written without a sign).
fn folded_sign(call: &CallNode<'_>, src: &[u8]) -> Option<(usize, usize)> {
    if !matches!(call.name().as_slice(), b"-@" | b"+@")
        || call.call_operator_loc().is_some()
        || call.arguments().is_some()
        || call.block().is_some()
    {
        return None;
    }
    let (sign, lit) = (
        call.location().start() as usize,
        call.receiver()?.location().start() as usize,
    );
    (sign < lit && src.get(lit).is_some_and(u8::is_ascii_digit)).then_some((sign, lit))
}

/// Each [`folded_sign`] inside `node`.
fn folded_signs(node: &Node<'_>, src: &[u8], out: &mut Vec<(usize, usize)>) {
    struct Signs<'a> {
        src: &'a [u8],
        out: &'a mut Vec<(usize, usize)>,
    }
    impl<'pr> Visit<'pr> for Signs<'_> {
        fn visit_call_node(&mut self, node: &CallNode<'pr>) {
            self.out.extend(folded_sign(node, self.src));
            ruby_prism::visit_call_node(self, node);
        }
    }
    Signs { src, out }.visit(node);
}

/// Whether `node` can be `(send [$_receiver !nil?] <name>)` once
/// whitequark's signs are folded: a plain `name` call, or a folded sign
/// around one (folding changes the node only under such a sign).
fn may_send(node: &Node<'_>, name: &[u8], src: &[u8]) -> bool {
    plain_send(node, name).is_some()
        || node.as_call_node().is_some_and(|c| {
            folded_sign(&c, src).is_some()
                && c.receiver().is_some_and(|r| plain_send(&r, name).is_some())
        })
}

impl Checker<'_> {
    /// `min_max_candidate` on an `array`/`return` of `children`, offending
    /// range `begin..end`.
    fn candidate(&mut self, children: &[Node<'_>], begin: usize, end: usize) {
        let [min, max] = children else {
            return;
        };
        let src = self.eq.src;
        let mut signs = vec![];
        if self.eq.fold_signed_numeric {
            if !may_send(min, b"min", src) || !may_send(max, b"max", src) {
                return;
            }
            folded_signs(min, src, &mut signs);
            folded_signs(max, src, &mut signs);
        }
        if signs.is_empty() {
            let (Some(a), Some(b)) = (plain_send(min, b"min"), plain_send(max, b"max")) else {
                return;
            };
            if self.eq.equal(&a, &b) {
                let loc = a.location();
                self.found.push(Some(Match {
                    begin,
                    end,
                    receiver: (loc.start() as usize, loc.end() as usize),
                }));
            }
            return;
        }
        let range = |n: &Node<'_>| (n.location().start() as usize, n.location().end() as usize);
        self.folded.push(Folded {
            slot: self.found.len(),
            begin,
            end,
            min: range(min),
            max: range(max),
            signs,
        });
        self.found.push(None);
    }
}

/// Heredoc bodies as (line break before the body, end of the terminator
/// line), which must stay intact where a sign is moved across them.
fn heredoc_bodies(root: &Node<'_>, src: &[u8]) -> Vec<(usize, usize)> {
    struct Bodies<'a> {
        src: &'a [u8],
        out: Vec<(usize, usize)>,
    }
    impl Bodies<'_> {
        /// The body starts at the start of the line holding its first byte
        /// (`first`), after the line break that ends some earlier line.
        fn add(&mut self, opening: Option<ruby_prism::Location<'_>>, first: usize, closing: usize) {
            if opening.is_some_and(|o| o.as_slice().starts_with(b"<<")) {
                let line = self.src[..first]
                    .iter()
                    .rposition(|&b| b == b'\n')
                    .unwrap_or(0);
                self.out.push((line, closing));
            }
        }
    }
    impl<'pr> Visit<'pr> for Bodies<'_> {
        fn visit_string_node(&mut self, n: &ruby_prism::StringNode<'pr>) {
            if let Some(c) = n.closing_loc() {
                self.add(
                    n.opening_loc(),
                    n.content_loc().start() as usize,
                    c.end() as usize,
                );
            }
        }
        fn visit_x_string_node(&mut self, n: &ruby_prism::XStringNode<'pr>) {
            let c = n.closing_loc();
            self.add(
                Some(n.opening_loc()),
                n.content_loc().start() as usize,
                c.end() as usize,
            );
        }
        fn visit_interpolated_string_node(&mut self, n: &ruby_prism::InterpolatedStringNode<'pr>) {
            if let Some(c) = n.closing_loc() {
                let first = n
                    .parts()
                    .iter()
                    .next()
                    .map_or(c.start(), |p| p.location().start());
                self.add(n.opening_loc(), first as usize, c.end() as usize);
            }
            ruby_prism::visit_interpolated_string_node(self, n);
        }
        fn visit_interpolated_x_string_node(
            &mut self,
            n: &ruby_prism::InterpolatedXStringNode<'pr>,
        ) {
            let c = n.closing_loc();
            let first = n
                .parts()
                .iter()
                .next()
                .map_or(c.start(), |p| p.location().start());
            self.add(Some(n.opening_loc()), first as usize, c.end() as usize);
            ruby_prism::visit_interpolated_x_string_node(self, n);
        }
    }
    let mut b = Bodies { src, out: vec![] };
    b.visit(root);
    b.out
}

/// Matches the [`Folded`] candidates (once per file): the source is
/// rewritten with each of their signs moved onto its literal and parsed
/// again, so Prism reads the signed literals as whitequark does, and each
/// candidate's elements are matched in that parse. A gap `-G1` becomes
/// `G'-1`: the gap shifted left by one byte, keeping the heredoc bodies that
/// start in it (pending bodies, interpolations and all) and blanking its own
/// trivia (spaces, comments, line breaks), so the expression stays on one
/// logical line. Every byte's move is tracked, so nodes are found and mapped
/// back by where their bytes went. `ParserEq` reads the rewritten text with
/// the gaps' line breaks back in place, for `__LINE__`.
fn resolve_folded(
    root: &Node<'_>,
    eq: &ParserEq<'_>,
    folded: &[Folded],
    found: &mut [Option<Match>],
) {
    let raw = eq.src;
    let mut signs: Vec<(usize, usize)> = folded
        .iter()
        .flat_map(|f| f.signs.iter().copied())
        .collect();
    signs.sort_unstable();
    signs.dedup();
    let mut bodies = heredoc_bodies(root, raw);
    bodies.sort_unstable();
    let mut parsed = raw.to_vec();
    let mut text = raw.to_vec();
    // `origin[i]`: the source offset of the byte now at `i`.
    let mut origin: Vec<usize> = (0..raw.len()).collect();
    // Last sign first: one inside an earlier sign's gap (in the
    // interpolation of a body that gap keeps) is moved before that gap
    // shifts it.
    for &(sign, lit) in signs.iter().rev() {
        // The bodies starting in this gap (they also end in it, before the
        // literal).
        let from = bodies.partition_point(|&(b, _)| b <= sign);
        let to = bodies.partition_point(|&(b, _)| b < lit);
        let kept = &bodies[from..to];
        let sign_origin = origin[sign];
        for i in sign + 1..lit {
            let keep = kept.iter().any(|&(b, e)| (b..e).contains(&i));
            parsed[i - 1] = if keep { parsed[i] } else { b' ' };
            text[i - 1] = if keep || raw[i] == b'\n' {
                text[i]
            } else {
                b' '
            };
            origin[i - 1] = origin[i];
        }
        parsed[lit - 1] = raw[sign];
        text[lit - 1] = raw[sign];
        origin[lit - 1] = sign_origin;
    }
    let mut moved_to = vec![0; raw.len()];
    for (i, &o) in origin.iter().enumerate() {
        moved_to[o] = i;
    }
    let result = ruby_prism::parse(&parsed);
    let new_root = result.node();
    let eq = ParserEq { src: &text, ..*eq };
    // An element starts where its first byte went (a leading sign: onto its
    // literal) and ends after its last byte.
    let target = |(start, end): (usize, usize)| {
        let s = moved_to[start];
        (s, s, moved_to[end - 1] + 1)
    };
    let targets: Vec<_> = folded
        .iter()
        .flat_map(|f| [target(f.min), target(f.max)])
        .collect();
    let nodes = nodes_at(&new_root, &targets);
    for (f, pair) in folded.iter().zip(nodes.chunks(2)) {
        let [Some(min), Some(max)] = pair else {
            continue;
        };
        let (Some(a), Some(b)) = (plain_send(min, b"min"), plain_send(max, b"max")) else {
            continue;
        };
        if !eq.equal(&a, &b) {
            continue;
        }
        // Back to the source (a receiver starting at a moved sign starts
        // where the sign was written).
        let loc = a.location();
        found[f.slot] = Some(Match {
            begin: f.begin,
            end: f.end,
            receiver: (
                origin[loc.start() as usize],
                origin[loc.end() as usize - 1] + 1,
            ),
        });
    }
}

/// For each target (`lo`, `hi`, `end`), the first node (outermost, in
/// source order) that ends at `end` and starts within `lo..=hi`, if it is a
/// call (the only kind [`plain_send`] takes), found in one walk of `root`.
fn nodes_at<'pr>(root: &Node<'pr>, targets: &[(usize, usize, usize)]) -> Vec<Option<Node<'pr>>> {
    struct Find<'a, 'pr> {
        /// Target indices by `end`.
        by_end: std::collections::HashMap<usize, Vec<usize>>,
        targets: &'a [(usize, usize, usize)],
        decided: Vec<bool>,
        found: Vec<Option<Node<'pr>>>,
    }
    impl<'pr> Find<'_, 'pr> {
        fn enter(&mut self, node: Node<'pr>) {
            let loc = node.location();
            let (s, e) = (loc.start() as usize, loc.end() as usize);
            let Some(ids) = self.by_end.get(&e) else {
                return;
            };
            for &i in ids {
                let (lo, hi, _) = self.targets[i];
                if !self.decided[i] && (lo..=hi).contains(&s) {
                    self.decided[i] = true;
                    self.found[i] = node.as_call_node().map(|c| c.as_node());
                }
            }
        }
    }
    impl<'pr> Visit<'pr> for Find<'_, 'pr> {
        fn visit_branch_node_enter(&mut self, node: Node<'pr>) {
            self.enter(node);
        }
        fn visit_leaf_node_enter(&mut self, node: Node<'pr>) {
            self.enter(node);
        }
    }
    let mut by_end: std::collections::HashMap<usize, Vec<usize>> = Default::default();
    for (i, &(_, _, end)) in targets.iter().enumerate() {
        by_end.entry(end).or_default().push(i);
    }
    let mut f = Find {
        by_end,
        targets,
        decided: vec![false; targets.len()],
        found: targets.iter().map(|_| None).collect(),
    };
    f.visit(root);
    f.found
}

/// The offense `add_offense` adds for a match: MSG with the receiver's and
/// the offender's source, corrected to `"#{receiver.source}.minmax"`.
fn offense(source: &SourceFile, m: &Match) -> Offense {
    let (rb, re) = m.receiver;
    let message = format!(
        "Use `{}.minmax` instead of `{}`.",
        source.exact_text(rb, re),
        source.exact_text(m.begin, m.end)
    );
    let message_state = source.formatted_state(&message);
    let mut replacement = vec![];
    source.buffer_bytes(rb, re, &mut replacement);
    replacement.extend_from_slice(b".minmax");
    Offense {
        cop_name: COP_NAME.to_string(),
        severity: Severity::Convention,
        message,
        message_state,
        begin: m.begin,
        end: m.end,
        correctable: true,
        edits: vec![Edit {
            begin: m.begin,
            end: m.end,
            replacement,
            replacement_json: None,
        }],
        ..Default::default()
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    /// (offense source, message, corrected source) for each offense.
    fn run(src: &str) -> Vec<(String, String, String)> {
        let result = ruby_prism::parse(src.as_bytes());
        assert!(result.errors().next().is_none(), "syntax error in {src:?}");
        let file = SourceFile::from_bytes("t.rb".into(), src.as_bytes().to_vec());
        let eq = ParserEq {
            src: src.as_bytes(),
            file_path: None,
            fold_signed_numeric: true,
            legacy_static_regexp: false,
            it_blocks: false,
            stale_heredoc_hash: false,
            transcoded: false,
            numblock: true,
        };
        let root = result.node();
        let mut offs = check(&file, &root, &NodeIndex::build(&root), &eq);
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

    #[test]
    fn spec_examples() {
        assert_eq!(
            run("[foo.min, foo.max]\n"),
            [(
                "[foo.min, foo.max]".into(),
                "Use `foo.minmax` instead of `[foo.min, foo.max]`.".into(),
                "foo.minmax\n".into()
            )]
        );
        assert_eq!(run("bar = foo.min, foo.max\n")[0].2, "bar = foo.minmax\n");
        assert_eq!(run("return foo.min, foo.max\n")[0].0, "foo.min, foo.max");
        for src in [
            "[foo.min, bar.max]\n",
            "[foo.min, foo.baz, foo.max]\n",
            "[min, max]\n",
            "return min, max\n",
            "[foo&.min, foo.max]\n",
            "[foo.min(1), foo.max]\n",
            "[foo.min { }, foo.max]\n",
            "[foo.max, foo.min]\n",
            "loop { next foo.min, foo.max }\n",
        ] {
            assert!(run(src).is_empty(), "{src}");
        }
    }

    #[test]
    fn whitequark_signed_literal() {
        assert_eq!(
            run("[- 1.foo.min, -1.foo.max]\n"),
            [(
                "[- 1.foo.min, -1.foo.max]".into(),
                "Use `- 1.foo.minmax` instead of `[- 1.foo.min, -1.foo.max]`.".into(),
                "- 1.foo.minmax\n".into()
            )]
        );
        assert_eq!(
            run("[x(- 1.foo).min, x(-1.foo).max]\n")[0].1,
            "Use `x(- 1.foo).minmax` instead of `[x(- 1.foo).min, x(-1.foo).max]`."
        );
        assert_eq!(
            run("return -\n1.foo.min, -1.foo.max\n")[0].2,
            "return -\n1.foo.minmax\n"
        );
        assert!(run("[- 1.min, 1.max]\n").is_empty());
        assert!(run("[- -1.min, 1.max]\n").is_empty());
    }

    #[test]
    fn whitequark_sign_across_heredoc_body() {
        let src = "[x(<<~STR, - # c\n  hello\nSTR\n  1.foo).min, x(\"hello\\n\", -1.foo).max]\n";
        let offs = run(src);
        assert_eq!(offs.len(), 1);
        assert_eq!(
            offs[0].2,
            "x(<<~STR, - # c\n  hello\nSTR\n  1.foo).minmax\n"
        );
        assert!(run(&src.replace("\"hello", "\"hellO")).is_empty());
        // Two candidates, one reparse; `__LINE__` in a kept body.
        let src = "[x(<<~S, - # c\n  #{__LINE__}\nS\n  1).min, x(\"#{2}\\n\", -1).max]\n\
                   [- 1.foo.min, -1.foo.max]\n";
        assert_eq!(run(src).len(), 2);
    }

    #[test]
    fn whitequark_sign_in_heredoc_interpolation() {
        // The inner gap's trivia is blanked though it lies in a body.
        let src = "[x(<<~S).min, x(<<~T).max]\n#{return - # c\n1}\nS\n#{return -1}\nT\n";
        assert_eq!(
            run(src)[0].1,
            "Use `x(<<~S).minmax` instead of `[x(<<~S).min, x(<<~T).max]`."
        );
        // An inner candidate in a body an outer gap shifts.
        let src = "[x(<<~S, - # c\n#{[- 1.min, -1.max]}\nS\n  1).min, y.max]\n";
        let offs = run(src);
        assert_eq!(offs.len(), 1);
        assert_eq!(offs[0].0, "[- 1.min, -1.max]");
        assert_eq!(
            offs[0].1,
            "Use `- 1.minmax` instead of `[- 1.min, -1.max]`."
        );
    }

    /// Elements that cannot be `min`/`max` sends never reach the reparse.
    #[test]
    fn folded_candidates_need_min_max_shapes() {
        let src =
            "[- 1, 1]\n[- 1.foo, - 2.bar]\nreturn - 1, 2\n[- 1.min, 1.foo]\n[- 1.min, -1.max]\n";
        let result = ruby_prism::parse(src.as_bytes());
        let eq = ParserEq {
            src: src.as_bytes(),
            file_path: None,
            fold_signed_numeric: true,
            legacy_static_regexp: false,
            it_blocks: false,
            stale_heredoc_hash: false,
            transcoded: false,
            numblock: true,
        };
        let mut v = Checker {
            eq: &eq,
            found: vec![],
            folded: vec![],
        };
        v.walk(&NodeIndex::build(&result.node()));
        assert_eq!(v.folded.len(), 1);
        assert_eq!(v.found.len(), 1);
    }

    #[test]
    fn complex_eq() {
        assert_eq!(run("[x(1i).min, x(1.0i).max]\n").len(), 1);
        assert!(run("[x(1i).min, x(2i).max]\n").is_empty());
    }

    #[test]
    fn rescue_list() {
        assert_eq!(
            run("begin\nrescue a.min, a.max\nend\n")[0].2,
            "begin\nrescue a.minmax\nend\n"
        );
    }
}
