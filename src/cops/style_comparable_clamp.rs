//! `Style/ComparableClamp`, matched on Prism's AST.
//!
//! Upstream (rubocop 1.92.3) has two checks:
//!
//! * `on_send` (`min`/`max`): `[[a, b].max, c].min` and the three other
//!   orders (`array_min_max?`): a Parser `send` (no arguments, a literal
//!   block is fine since the `send` sits inside the `block`) on a
//!   two-element array literal, one of whose elements (first or second) is
//!   the other method's `send` (no arguments, no literal block) on a
//!   two-element array literal. Reported on the `send`, no correction.
//! * `on_if`: `if_elsif_else_condition?`, i.e.
//!   `(if (send _ :< _) _ (if (send _ :< _) _ _))` with the eight `<`/`>`
//!   unifications of `x`, `min` and `max`. Unification is Parser `==`,
//!   reproduced with `ParserEq`. Parser `if` nodes are Prism IfNode
//!   (`if`, `elsif`, ternary, modifier) and UnlessNode, whose children are
//!   swapped (`(if cond else_body body)`); the inner `if` is an `elsif`
//!   or a lone `if`/`unless`/ternary statement in the `else` clause.
//!   Upstream then takes `node.branches`: only an `if`/`elsif` followed by
//!   an `elsif` gives three branches; a ternary, an `unless` or an `if` in
//!   an `else` give fewer, and `else_body.source` raises `NoMethodError`
//!   (reproduced as a cop error at the node). The correction replaces the
//!   `if` (through its `end`) with `x.clamp(min, max)`; for an `elsif`
//!   (whose Parser range ends at its last branch) it inserts `else\n`
//!   before and replaces the range with the `elsif`'s column plus
//!   `configured_indentation_width` spaces and the call.
//!
//! `IndentationWidth`/`Layout/IndentationWidth: Width` is used as
//! `' ' * width` in the `elsif` correction: floats truncate, and negative
//! numbers, NaN/Inf, bignums and non-numbers raise there (a cop error, the
//! offense dropped, only when the corrector block runs, i.e. on enabled
//! lines). Only widths over 65536 or floats beyond `long` go to the bridge.
//!
//! The message is `format(MSG, prefer:)`: a binary string when `prefer`
//! quotes non-ASCII bytes of a `# encoding: binary` source.

use super::nodes::Kind;
use super::util::{ParserEq, literal_block, operator_method, parser_args, send_range};
use crate::config::{Config, CopConfig, Value};
use crate::offense::{Offense, Severity};
use ruby_prism::{IfNode, Node, StatementsNode, UnlessNode};

pub const COP_NAME: &str = "Style/ComparableClamp";

const MSG_MIN_MAX: &str = "Use `Comparable#clamp` instead.";

pub const COP: super::Cop = super::Cop {
    status: super::Status::Verified,
    native: Some(&ComparableClamp),
    notes: "0 diffs (offenses, -a, -A): spec corpus, real-world corpus, rubocop spec \
            suite, minicorpus; edge files (all 8 min/max nestings and non-matches, \
            `&.`, blocks/numblock/`it`, operator assignment, 8 if/elsif orders, \
            ternary/unless/nested-if NoMethodError shapes, parenthesized receivers, \
            heredocs, `__END__`, directives, CRLF, BOM, ISO-8859-1, Shift_JIS, \
            `# encoding: binary` messages) at 2.3 (no offenses), 2.4, 2.7, 3.3 (both \
            engines) and 3.4. IndentationWidth/Layout Width: ints, floats, \
            negatives, NaN/Inf, bignum, strings, symbols, true, arrays, hashes, nil, \
            false natively (upstream's String#* exceptions reproduced); widths over \
            65536 or floats beyond long go to the bridge.",
};

pub struct ComparableClamp;

struct Configured {
    width: Width,
}

/// `SPACE * configured_indentation_width`: a width, or the exception
/// `String#*` raises for it (class, message).
#[derive(Clone, Debug, PartialEq)]
enum Width {
    Spaces(usize),
    Raise(&'static str, String),
}

/// Widths past this go to the bridge: Ruby would build (or fail to
/// allocate) a string that large.
const MAX_WIDTH: u64 = 1 << 16;

/// `cop_config['IndentationWidth'] || config.for_cop('Layout/IndentationWidth')['Width'] || 2`,
/// then `' ' * width` (`NUM2LONG`).
fn configured_indentation_width(cop_config: &CopConfig, config: &Config) -> Result<Width, String> {
    let iw = config.for_cop("Layout/IndentationWidth");
    let v = [
        cop_config.get("IndentationWidth"),
        iw.and_then(|c| c.get("Width")),
    ]
    .into_iter()
    .flatten()
    .find(|v| !matches!(v, Value::Nil | Value::Bool(false)));
    let Some(v) = v else {
        return Ok(Width::Spaces(2));
    };
    let negative = || Ok(Width::Raise("ArgumentError", "negative argument".into()));
    let type_error = |class: &str| {
        Ok(Width::Raise(
            "TypeError",
            format!("no implicit conversion of {class} into Integer"),
        ))
    };
    match v {
        Value::Int(i) if *i < 0 => negative(),
        Value::Int(i) if (*i as u64) <= MAX_WIDTH => Ok(Width::Spaces(*i as usize)),
        Value::BigInt(_) => Ok(Width::Raise(
            "RangeError",
            "bignum too big to convert into `long'".into(),
        )),
        Value::Float(f) if f.is_nan() => Ok(Width::Raise(
            "RangeError",
            "float NaN out of range of integer".into(),
        )),
        Value::Float(f) if f.is_infinite() => Ok(Width::Raise(
            "RangeError",
            format!(
                "float {}Inf out of range of integer",
                if *f < 0.0 { "-" } else { "" }
            ),
        )),
        // Truncated toward zero; `-0.5` is 0.
        Value::Float(f) if *f <= -1.0 && *f > -9.0e18 => negative(),
        Value::Float(f) if *f > -1.0 && f.trunc() <= MAX_WIDTH as f64 => {
            Ok(Width::Spaces(f.trunc() as usize))
        }
        Value::Str(_) => type_error("String"),
        Value::Sym(_) => type_error("Symbol"),
        Value::Bool(true) => type_error("true"),
        Value::Array(_) => type_error("Array"),
        Value::Hash(_) => type_error("Hash"),
        Value::Regexp(_) => type_error("Regexp"),
        // Huge integers and floats (`RangeError` with `%.10g`, or an
        // allocation failure).
        other => Err(format!("unsupported indentation width {}", other.to_s())),
    }
}

impl super::NativeCop for ComparableClamp {
    fn name(&self) -> &'static str {
        COP_NAME
    }

    fn configure(
        &self,
        cop_config: &CopConfig,
        config: &Config,
    ) -> Result<Box<dyn super::ConfiguredCop>, String> {
        Ok(Box::new(Configured {
            width: configured_indentation_width(cop_config, config)?,
        }))
    }

    fn native_autocorrect(&self) -> bool {
        true
    }
}

impl super::ConfiguredCop for Configured {
    fn investigate(&self, file: &super::FileContext<'_>) -> Vec<Offense> {
        use std::os::unix::ffi::OsStrExt;
        let whitequark = file.config.parser_engine() == "parser_whitequark";
        let enc = file.source.encoding();
        let mut w = Walker {
            file,
            width: &self.width,
            whitequark,
            eq: ParserEq {
                src: &file.source.raw,
                file_path: Some(file.path.as_os_str().as_bytes()),
                fold_signed_numeric: whitequark,
                legacy_static_regexp: whitequark && file.config.target_ruby_version() < 3.3,
                it_blocks: crate::cops::util::parser_it_blocks(file.config),
                stale_heredoc_hash: false,
                transcoded: !enc.is_binary() && enc.name != "UTF-8",
                numblock: true,
            },
            offenses: vec![],
        };
        let nodes = file.nodes();
        for id in nodes.ids_of_any(&[
            Kind::IfNode,
            Kind::UnlessNode,
            Kind::CallNode,
            Kind::CallOrWriteNode,
            Kind::CallAndWriteNode,
            Kind::CallOperatorWriteNode,
        ]) {
            w.on_node(nodes.node(id));
        }
        w.offenses
    }
}

/// A Parser child of an `if`: nil, one node, or an implicit `begin` of
/// several statements.
enum Child<'pr> {
    Nil,
    One(Node<'pr>),
    Begin(Vec<Node<'pr>>),
}

impl<'pr> Child<'pr> {
    fn of(stmts: Option<StatementsNode<'pr>>) -> Child<'pr> {
        let Some(s) = stmts else {
            return Child::Nil;
        };
        let body: Vec<Node<'pr>> = s.body().iter().collect();
        match body.len() {
            0 => Child::Nil,
            1 => Child::One(body.into_iter().next().unwrap()),
            _ => Child::Begin(body),
        }
    }

    fn range(&self) -> Option<(usize, usize)> {
        match self {
            Child::Nil => None,
            Child::One(n) => Some((n.location().start() as usize, n.location().end() as usize)),
            Child::Begin(v) => Some((
                v[0].location().start() as usize,
                v[v.len() - 1].location().end() as usize,
            )),
        }
    }
}

/// A Parser `if` node made from a Prism IfNode or UnlessNode.
struct PIf<'pr> {
    node: Node<'pr>,
    cond: Node<'pr>,
    /// Parser `children[1]` and `children[2]`.
    c1: Child<'pr>,
    c2: Child<'pr>,
    ternary: bool,
    unless: bool,
    elsif: bool,
    /// `loc.else` exists.
    has_else: bool,
}

fn pif<'pr>(node: &Node<'pr>) -> Option<PIf<'pr>> {
    if let Some(n) = node.as_if_node() {
        return Some(from_if(&n));
    }
    node.as_unless_node().map(|n| from_unless(&n))
}

fn from_if<'pr>(n: &IfNode<'pr>) -> PIf<'pr> {
    let kw = n.if_keyword_loc();
    let (c2, has_else) = match n.subsequent() {
        None => (Child::Nil, false),
        Some(s) => match s.as_else_node() {
            Some(e) => (Child::of(e.statements()), true),
            None => (Child::One(s), true),
        },
    };
    PIf {
        node: n.as_node(),
        cond: n.predicate(),
        c1: Child::of(n.statements()),
        c2,
        ternary: kw.is_none(),
        unless: false,
        elsif: kw.is_some_and(|k| k.as_slice() == b"elsif"),
        has_else,
    }
}

fn from_unless<'pr>(n: &UnlessNode<'pr>) -> PIf<'pr> {
    let else_clause = n.else_clause();
    PIf {
        node: n.as_node(),
        cond: n.predicate(),
        has_else: else_clause.is_some(),
        c1: else_clause.map_or(Child::Nil, |e| Child::of(e.statements())),
        c2: Child::of(n.statements()),
        ternary: false,
        unless: true,
        elsif: false,
    }
}

impl<'pr> PIf<'pr> {
    /// rubocop-ast's `IfNode#branches` (`if_branch`/`else_branch` are
    /// normalized for `unless`).
    fn into_branches(self) -> Vec<Child<'pr>> {
        let (if_branch, else_branch) = if self.unless {
            (self.c2, self.c1)
        } else {
            (self.c1, self.c2)
        };
        if self.ternary {
            return vec![if_branch, else_branch];
        }
        if !self.has_else {
            return vec![if_branch];
        }
        let mut v = vec![if_branch];
        match else_branch {
            Child::One(n) if n.as_if_node().is_some_and(|i| is_elsif(&i)) => {
                v.extend(pif(&n).unwrap().into_branches());
            }
            other => v.push(other),
        }
        v
    }

    /// End of the Parser expression of an `elsif` (`condition_map`, no
    /// `end` token): the else branch, else keyword, body or condition.
    fn elsif_end(n: &IfNode<'_>) -> usize {
        match n.subsequent() {
            Some(s) => match s.as_else_node() {
                Some(e) => match Child::of(e.statements()).range() {
                    Some((_, end)) => end,
                    None => e.else_keyword_loc().end() as usize,
                },
                None => match s.as_if_node() {
                    Some(i) => Self::elsif_end(&i),
                    None => s.location().end() as usize,
                },
            },
            None => match Child::of(n.statements()).range() {
                Some((_, end)) => end,
                None => match n.then_keyword_loc() {
                    Some(t) => t.end() as usize,
                    None => n.predicate().location().end() as usize,
                },
            },
        }
    }
}

fn is_elsif(n: &IfNode<'_>) -> bool {
    n.if_keyword_loc().is_some_and(|k| k.as_slice() == b"elsif")
}

/// A Parser `(send recv op arg)` with `op` `<` or `>`.
struct Cmp<'pr> {
    recv: Node<'pr>,
    less: bool,
    arg: Node<'pr>,
}

fn cmp<'pr>(node: &Node<'pr>) -> Option<Cmp<'pr>> {
    let call = node.as_call_node()?;
    if call.is_safe_navigation() || literal_block(&call).is_some() {
        return None;
    }
    let less = match call.name().as_slice() {
        b"<" => true,
        b">" => false,
        _ => return None,
    };
    let recv = call.receiver()?;
    let args = parser_args(call.arguments(), call.block());
    if args.len() != 1 {
        return None;
    }
    Some(Cmp {
        recv,
        less,
        arg: args.into_iter().next().unwrap(),
    })
}

struct Walker<'a, 'f> {
    file: &'a super::FileContext<'f>,
    width: &'a Width,
    whitequark: bool,
    eq: ParserEq<'a>,
    offenses: Vec<Offense>,
}

impl<'pr> Walker<'_, '_> {
    fn sx(&self, n: &Node<'_>) -> Vec<u8> {
        self.eq.sexp(n)
    }

    fn sx_child(&self, c: &Child<'_>) -> Vec<u8> {
        match c {
            Child::Nil => b"nil".to_vec(),
            Child::One(n) => self.sx(n),
            Child::Begin(v) => {
                let mut out = b"(begin".to_vec();
                for n in v {
                    out.push(b' ');
                    out.extend(self.sx(n));
                }
                out.push(b')');
                out
            }
        }
    }

    /// The (x, bound) readings of a comparison as a minimum check
    /// (`x < min`, `min > x`) or a maximum check (`max < x`, `x > max`).
    fn readings<'n>(c: &'n Cmp<'pr>, min: bool) -> (&'n Node<'pr>, &'n Node<'pr>) {
        // (x, bound)
        if c.less == min {
            (&c.recv, &c.arg)
        } else {
            (&c.arg, &c.recv)
        }
    }

    /// `if_elsif_else_condition?`.
    fn matches(&self, outer: &PIf<'pr>) -> bool {
        let Some(c1) = cmp(&outer.cond) else {
            return false;
        };
        let Child::One(inner) = &outer.c2 else {
            return false;
        };
        let Some(inner) = pif(inner) else {
            return false;
        };
        let Some(c2) = cmp(&inner.cond) else {
            return false;
        };
        let a = self.sx_child(&outer.c1);
        let b = self.sx_child(&inner.c1);
        let x3 = self.sx_child(&inner.c2);
        [true, false].into_iter().any(|first_min| {
            let (x1, v1) = Self::readings(&c1, first_min);
            let (x2, v2) = Self::readings(&c2, !first_min);
            let x = self.sx(x1);
            self.sx(v1) == a && self.sx(v2) == b && self.sx(x2) == x && x3 == x
        })
    }

    fn text(&self, (b, e): (usize, usize)) -> Vec<u8> {
        let mut out = vec![];
        self.file.source.buffer_bytes(b, e, &mut out);
        out
    }

    fn node_range(n: &Node<'_>) -> (usize, usize) {
        (n.location().start() as usize, n.location().end() as usize)
    }

    /// `parenthesize_if_needed`.
    fn needs_parens(&self, c: &Child<'_>) -> bool {
        let Child::One(n) = c else {
            return false;
        };
        if n.as_and_node().is_some()
            || n.as_or_node().is_some()
            || n.as_if_node().is_some()
            || n.as_unless_node().is_some()
            || n.as_range_node().is_some()
            || is_assignment(n)
        {
            return true;
        }
        let Some(call) = n.as_call_node() else {
            return false;
        };
        if call.is_safe_navigation() || literal_block(&call).is_some() {
            return false;
        }
        if self.whitequark && super::util::signed_numeric(&call).is_some() {
            return false;
        }
        operator_method(call.name().as_slice())
    }

    fn on_if(&mut self, outer: PIf<'pr>) {
        if !self.matches(&outer) {
            return;
        }
        let begin = outer.node.location().start() as usize;
        let elsif = outer.elsif;
        let end = if elsif {
            PIf::elsif_end(&outer.node.as_if_node().unwrap())
        } else {
            outer.node.location().end() as usize
        };
        let c = cmp(&outer.cond).expect("matched comparison");
        let (lhs_range, rhs_range, less) =
            (Self::node_range(&c.recv), Self::node_range(&c.arg), c.less);
        let branches = outer.into_branches();
        let get = |i: usize| branches.get(i).and_then(|c| c.range());
        let Some(else_range) = get(2) else {
            let (line, column) = self.file.source.line_index().line_col(begin);
            self.file.cop_error(super::CopError {
                cop: COP_NAME,
                line: Some(line as u64),
                column: Some(column as u64),
                class: "NoMethodError".into(),
                message: "undefined method `source' for nil".into(),
            });
            return;
        };
        let (Some(if_range), Some(elsif_range)) = (get(0), get(1)) else {
            // Unreachable for a match: both are bound comparison operands.
            return;
        };
        let else_src = self.text(else_range);
        let lhs = self.text(lhs_range);
        let rhs = self.text(rhs_range);
        let min_condition = (lhs == else_src && less) || (rhs == else_src && !less);
        let (min, max) = if min_condition {
            (self.text(if_range), self.text(elsif_range))
        } else {
            (self.text(elsif_range), self.text(if_range))
        };
        let mut prefer = vec![];
        if self.needs_parens(&branches[2]) {
            prefer.push(b'(');
            prefer.extend_from_slice(&else_src);
            prefer.push(b')');
        } else {
            prefer.extend_from_slice(&else_src);
        }
        prefer.extend_from_slice(b".clamp(");
        prefer.extend_from_slice(&min);
        prefer.extend_from_slice(b", ");
        prefer.extend_from_slice(&max);
        prefer.push(b')');

        if self
            .offenses
            .iter()
            .any(|o| o.begin == begin && o.end == end)
        {
            return;
        }
        let mut corrector = crate::corrector::Corrector::new(self.file.source.raw.len());
        let ok = if elsif {
            let width = match self.width {
                Width::Spaces(w) => *w,
                // `indentation(node)` raises in the corrector block, which
                // `add_offense` runs only on enabled lines; the offense is
                // then not added.
                Width::Raise(class, message) => {
                    if self.file.enabled_lines(COP_NAME, begin, end) {
                        let (line, column) = self.file.source.line_index().line_col(begin);
                        self.file.cop_error(super::CopError {
                            cop: COP_NAME,
                            line: Some(line as u64),
                            column: Some(column as u64),
                            class: (*class).into(),
                            message: message.clone(),
                        });
                        return;
                    }
                    0
                }
            };
            let (_, column) = self.file.source.line_index().line_col(begin);
            let mut text = vec![b' '; column + width];
            text.extend_from_slice(&prefer);
            corrector
                .insert_before(begin, end, b"else\n".to_vec())
                .is_ok()
                && corrector.replace(begin, end, text).is_ok()
        } else {
            corrector.replace(begin, end, prefer.clone()).is_ok()
        };
        // `format(MSG, prefer:)`: a binary string when `prefer` quotes
        // non-ASCII bytes of a `# encoding: binary` source.
        let mut message = b"Use `".to_vec();
        message.extend_from_slice(&prefer);
        message.extend_from_slice(b"` instead of `if/elsif/else`.");
        let message =
            crate::source::Quote::of_bytes(&message, self.file.source.encoding().is_binary());
        let message_state = message.state(crate::rstring::State::FORMATTED_BINARY);
        self.offenses.push(Offense {
            cop_name: COP_NAME.to_string(),
            severity: Severity::Convention,
            message: message.text,
            message_state,
            begin,
            end,
            correctable: true,
            corrector: ok.then_some(corrector),
            ..Default::default()
        });
    }

    /// `on_send` for the read `send` of an attribute operator assignment.
    fn on_write_read(
        &mut self,
        name: &[u8],
        safe_nav: bool,
        recv: Option<Node<'pr>>,
        selector: Option<ruby_prism::Location<'pr>>,
    ) {
        let (Some(r), Some(sel)) = (&recv, selector) else {
            return;
        };
        let range = (r.location().start() as usize, sel.end() as usize);
        self.on_send(name, safe_nav, true, recv, range);
    }

    /// `on_send` for a Parser `send`: `name` called on `recv` (without
    /// arguments when `no_args`), spanning `range`.
    fn on_send(
        &mut self,
        name: &[u8],
        safe_nav: bool,
        no_args: bool,
        recv: Option<Node<'pr>>,
        (begin, end): (usize, usize),
    ) {
        let inner_name: &[u8] = match name {
            b"min" => b"max",
            b"max" => b"min",
            _ => return,
        };
        if safe_nav || !no_args {
            return;
        }
        let Some(recv) = recv else {
            return;
        };
        let Some(arr) = recv.as_array_node() else {
            return;
        };
        let elems: Vec<Node<'_>> = arr.elements().iter().collect();
        if elems.len() != 2 {
            return;
        }
        let is_inner = |n: &Node<'_>| {
            n.as_call_node().is_some_and(|c| {
                c.name().as_slice() == inner_name
                    && !c.is_safe_navigation()
                    && c.block().is_none()
                    && c.arguments().is_none()
                    && c.receiver()
                        .and_then(|r| r.as_array_node().map(|a| a.elements().len() == 2))
                        .unwrap_or(false)
            })
        };
        if !(is_inner(&elems[0]) || is_inner(&elems[1])) {
            return;
        }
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
            message: MSG_MIN_MAX.to_string(),
            begin,
            end,
            ..Default::default()
        });
    }
}

/// rubocop-ast's `assignment?`: `lvasgn ivasgn cvasgn gvasgn casgn masgn
/// op_asgn or_asgn and_asgn`.
fn is_assignment(n: &Node<'_>) -> bool {
    matches!(
        n,
        Node::LocalVariableWriteNode { .. }
            | Node::InstanceVariableWriteNode { .. }
            | Node::ClassVariableWriteNode { .. }
            | Node::GlobalVariableWriteNode { .. }
            | Node::ConstantWriteNode { .. }
            | Node::ConstantPathWriteNode { .. }
            | Node::MultiWriteNode { .. }
            | Node::LocalVariableOperatorWriteNode { .. }
            | Node::InstanceVariableOperatorWriteNode { .. }
            | Node::ClassVariableOperatorWriteNode { .. }
            | Node::GlobalVariableOperatorWriteNode { .. }
            | Node::ConstantOperatorWriteNode { .. }
            | Node::ConstantPathOperatorWriteNode { .. }
            | Node::CallOperatorWriteNode { .. }
            | Node::IndexOperatorWriteNode { .. }
            | Node::LocalVariableOrWriteNode { .. }
            | Node::InstanceVariableOrWriteNode { .. }
            | Node::ClassVariableOrWriteNode { .. }
            | Node::GlobalVariableOrWriteNode { .. }
            | Node::ConstantOrWriteNode { .. }
            | Node::ConstantPathOrWriteNode { .. }
            | Node::CallOrWriteNode { .. }
            | Node::IndexOrWriteNode { .. }
            | Node::LocalVariableAndWriteNode { .. }
            | Node::InstanceVariableAndWriteNode { .. }
            | Node::ClassVariableAndWriteNode { .. }
            | Node::GlobalVariableAndWriteNode { .. }
            | Node::ConstantAndWriteNode { .. }
            | Node::ConstantPathAndWriteNode { .. }
            | Node::CallAndWriteNode { .. }
            | Node::IndexAndWriteNode { .. }
    )
}

impl<'pr> Walker<'_, '_> {
    /// The old walk's `visit_*` overrides, before they recursed.
    fn on_node(&mut self, n: &Node<'pr>) {
        if let Some(node) = n.as_if_node() {
            let node = &node;
            self.on_if(from_if(node));
        } else if let Some(node) = n.as_unless_node() {
            let node = &node;
            self.on_if(from_unless(node));
        } else if let Some(node) = n.as_call_node() {
            let node = &node;
            let no_args = parser_args(node.arguments(), node.block()).is_empty();
            self.on_send(
                node.name().as_slice(),
                node.is_safe_navigation(),
                no_args,
                node.receiver(),
                send_range(node),
            );
        } else if let Some(node) = n.as_call_or_write_node() {
            let node = &node;
            // `recv.min ||= v` (`+=`, `&&=`): Parser's `(or_asgn (send recv :min) v)`
            // holds the read as a `send`, from the receiver to the selector.
            self.on_write_read(
                node.read_name().as_slice(),
                node.is_safe_navigation(),
                node.receiver(),
                node.message_loc(),
            );
        } else if let Some(node) = n.as_call_and_write_node() {
            let node = &node;
            self.on_write_read(
                node.read_name().as_slice(),
                node.is_safe_navigation(),
                node.receiver(),
                node.message_loc(),
            );
        } else if let Some(node) = n.as_call_operator_write_node() {
            let node = &node;
            self.on_write_read(
                node.read_name().as_slice(),
                node.is_safe_navigation(),
                node.receiver(),
                node.message_loc(),
            );
        }
    }
}

#[cfg(test)]
mod tests {
    //! Spot checks; expectations taken from upstream RuboCop 1.92.3.

    use super::*;
    use crate::config::{ConfigOptions, ConfigStore};
    use crate::cops::{FileContext, NativeCop};
    use crate::source::SourceFile;
    use std::sync::atomic::{AtomicUsize, Ordering};

    static N: AtomicUsize = AtomicUsize::new(0);

    /// (offense source, message) per offense, the corrected source and the
    /// cop errors' (line, column).
    type Run = (Vec<(String, String)>, String, Vec<(u64, u64)>);

    fn run(src: &str) -> Run {
        run_with("", src)
    }

    fn run_with(extra_config: &str, src: &str) -> Run {
        let dir = std::env::temp_dir().join(format!(
            "rubocop-native-comparable-clamp-{}-{}",
            std::process::id(),
            N.fetch_add(1, Ordering::SeqCst)
        ));
        std::fs::create_dir_all(&dir).unwrap();
        std::fs::write(
            dir.join(".rubocop.yml"),
            format!(
                "AllCops:\n  TargetRubyVersion: 3.3\nStyle/ComparableClamp:\n  Enabled: true\n{extra_config}"
            ),
        )
        .unwrap();
        let mut opts = ConfigOptions::new(dir.clone());
        opts.home = None;
        opts.xdg_config_home = None;
        let store = ConfigStore::new(opts).unwrap();
        let config = store.for_dir(&dir).unwrap();
        let cop_config = config.for_badge_owned(COP_NAME);
        let cop = ComparableClamp.configure(&cop_config, &config).unwrap();
        let path = dir.join("t.rb");
        let source = SourceFile::from_bytes(path.clone(), src.as_bytes().to_vec());
        let parse = ruby_prism::parse(&source.raw);
        let file = FileContext::new(&path, &source, &parse, &config);
        let mut offenses = cop.investigate(&file);
        offenses.sort_by_key(|o| o.begin);
        let mut all = crate::corrector::Corrector::new(source.raw.len());
        for o in &offenses {
            if let Some(c) = &o.corrector {
                all.merge(c).unwrap();
            }
        }
        let fixed = String::from_utf8(all.rewrite(&source.raw)).unwrap();
        let errors = file
            .errors
            .borrow()
            .iter()
            .map(|e| (e.line.unwrap(), e.column.unwrap()))
            .collect();
        let summary = offenses
            .iter()
            .map(|o| (src[o.begin..o.end].to_string(), o.message.clone()))
            .collect();
        let _ = std::fs::remove_dir_all(&dir);
        (summary, fixed, errors)
    }

    #[test]
    fn if_elsif_else() {
        let (o, fixed, errors) = run("if x < low\n  low\nelsif high < x\n  high\nelse\n  x\nend\n");
        assert_eq!(o.len(), 1);
        assert_eq!(
            o[0].1,
            "Use `x.clamp(low, high)` instead of `if/elsif/else`."
        );
        assert_eq!(fixed, "x.clamp(low, high)\n");
        assert!(errors.is_empty());
    }

    #[test]
    fn elsif_and_parentheses() {
        let src = "if a\n  b\nelsif x > high\n  high\nelsif low > x\n  low\nelse\n  a + b\nend\n";
        let (o, _, _) = run(src);
        assert!(o.is_empty());
        let src =
            "if a\n  b\nelsif a + b > high\n  high\nelsif low > a + b\n  low\nelse\n  a + b\nend\n";
        let (o, fixed, _) = run(src);
        assert_eq!(o.len(), 1);
        assert!(o[0].0.starts_with("elsif") && o[0].0.ends_with("a + b"));
        assert_eq!(fixed, "if a\n  b\nelse\n  (a + b).clamp(low, high)\nend\n");
    }

    #[test]
    fn operands_compare_structurally() {
        // Parser `==` ignores block delimiters and spacing.
        let src = "if foo { 1 } < low\n  low\nelsif high < foo {  1  }\n  high\nelse\n  foo do 1 end\nend\n";
        let (o, fixed, _) = run(src);
        assert_eq!(o.len(), 1);
        assert_eq!(fixed, "foo do 1 end.clamp(high, low)\n");
        let src = "if (a ? b : c) < low\n  low\nelsif high < (if a then b else c end)\n  high\nelse\n  (a ? b : c)\nend\n";
        assert_eq!(run(src).0.len(), 1);
        let src = "if foo { |x| x } < low\n  low\nelsif high < foo { |y| y }\n  high\nelse\n  foo { |x| x }\nend\n";
        assert!(run(src).0.is_empty());
    }

    #[test]
    fn shapes_upstream_raises_on() {
        let (o, _, errors) = run("y = x < low ? low : high < x ? high : x\n");
        assert!(o.is_empty());
        assert_eq!(errors, vec![(1, 4)]);
        let (_, _, errors) =
            run("unless x < low\n  if high < x then high else x end\nelse\n  low\nend\n");
        assert_eq!(errors, vec![(1, 0)]);
    }

    #[test]
    fn min_max() {
        let (o, _, _) = run(
            "[[x, low].max, high].min\n[low, [x, high].min].max { }\n[[x, low].max { }, high].min\n",
        );
        let got: Vec<&str> = o.iter().map(|(s, _)| s.as_str()).collect();
        assert_eq!(
            got,
            vec!["[[x, low].max, high].min", "[low, [x, high].min].max"]
        );
        assert_eq!(o[0].1, MSG_MIN_MAX);
    }

    #[test]
    fn min_max_read_by_operator_assignment() {
        // Parser: `(or_asgn (send (array ...) :min) ...)`; `&.` is a csend.
        let (o, _, _) = run(
            "[[x, low].max, high].min ||= f\n[low, [x, high].min].max &&= f\n\
             [[x, low].max, high].min += 1\n[[x, low].max, high]&.min ||= f\n",
        );
        let got: Vec<&str> = o.iter().map(|(s, _)| s.as_str()).collect();
        assert_eq!(
            got,
            vec![
                "[[x, low].max, high].min",
                "[low, [x, high].min].max",
                "[[x, low].max, high].min"
            ]
        );
    }

    #[test]
    fn indentation_widths() {
        let src = "if c\n  1\nelsif v < 0\n  0\nelsif v > 9\n  9\nelse\n  v\nend\n";
        let width = |w: &str| run_with(&format!("  IndentationWidth: {w}\n"), src);
        assert_eq!(width("4").1, "if c\n  1\nelse\n    v.clamp(0, 9)\nend\n");
        assert_eq!(width("2.9").1, "if c\n  1\nelse\n  v.clamp(0, 9)\nend\n");
        assert_eq!(width("-0.5").1, "if c\n  1\nelse\nv.clamp(0, 9)\nend\n");
        assert_eq!(width("~").1, "if c\n  1\nelse\n  v.clamp(0, 9)\nend\n");
        for w in [
            "-1",
            "-1.5",
            "'4'",
            ":a",
            ".nan",
            "-.inf",
            "true",
            "[1]",
            "{a: 1}",
            "99999999999999999999",
        ] {
            let (o, fixed, errors) = width(w);
            assert!(o.is_empty(), "{w}");
            assert_eq!(fixed, src);
            assert_eq!(errors, vec![(3, 0)], "{w}");
        }
    }
}
