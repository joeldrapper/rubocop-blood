//! `Layout/SpaceAroundOperators` (rubocop 1.92.3), on Prism's AST.
//!
//! Upstream walks the Parser AST; each callback maps to Prism nodes:
//!
//! | upstream | Prism |
//! |---|---|
//! | `on_sclass` | `SingletonClassNode` |
//! | `on_pair` (hash rockets) | `AssocNode` in a `HashNode` / `KeywordHashNode` |
//! | `on_if` (ternaries) | `IfNode` without an `if` keyword |
//! | `on_resbody` | `RescueNode` with `=>` |
//! | `on_send` | `CallNode` (not `&.`; not the call of a `MatchWriteNode`, a `match_with_lvasgn` in Parser) |
//! | `on_*asgn`, `on_masgn`, `on_op_asgn`, `on_or_asgn`, `on_and_asgn` | the `*WriteNode`s |
//! | `on_class` | `ClassNode` with a superclass |
//! | `on_def` / `on_defs` (endless) | `DefNode` with `=` |
//! | `on_and` / `on_or` | `AndNode` / `OrNode` |
//! | `on_match_pattern`, `on_match_alt`, `on_match_as` | `MatchRequiredNode`, `AlternationPatternNode`, `CapturePatternNode` |
//!
//! Parser's quirks are kept: `on_csend` is not aliased, so nothing reached
//! through `&.` is checked; an index assignment (`a[i] = v`) is a setter
//! `send` whose "right operand" is its first index; `int / rational`
//! (`1/3r`) is never checked; and with `AllowForAlignment: false` extra space
//! before an operator is accepted.
//!
//! Spacing is measured on the buffer's source, in which CRLF is LF:
//! `range_with_surrounding_space` steps over a CRLF as one newline.
//! `PrecedingFollowingAlignment` is the shared port in
//! [`super::mixins::preceding_following_alignment`], built (with the file's
//! tokens) only when an alignment question comes up.

use super::FileContext;
use super::mixins::preceding_following_alignment::{Alignment, EqualsAlignment, Rng};
use crate::config::{Config, CopConfig, Value};
use crate::corrector::Corrector;
use crate::offense::{Edit, Offense, Severity};
use ruby_prism::{Location, Node, NodeList, Visit};
use std::cell::OnceCell;
use std::collections::{HashMap, HashSet};

#[allow(clippy::needless_update)] // keeps fields added to `Cop` later at their defaults
pub const COP: super::Cop = super::Cop {
    native: Some(&SpaceAroundOperators),
    status: super::Status::Verified,
    notes: "Shares `PrecedingFollowingAlignment` (`src/cops/mixins`) with `Layout/ExtraSpacing`. Native autocorrect. 0 diffs: spec corpus (offenses and -A), 10 corpus variants, -a/-A on rails, mastodon and discourse, every option (AllowForAlignment: false, EnforcedStyleForExponentOperator/EnforcedStyleForRationalLiterals: space, ExtraSpacing ForceEqualSignAlignment, HashAlignment table) and TargetRubyVersion 2.7/3.0/3.4, adversarial files (CRLF, multibyte, BOM, __END__, binary encoding, tabs, heredocs, comments, line continuations, directives) with -a/-A output byte for byte.",
    ..super::Cop::BRIDGE
};

pub const COP_NAME: &str = "Layout/SpaceAroundOperators";

/// The native-cop hook.
pub struct SpaceAroundOperators;

#[derive(Debug, Clone, Default)]
pub struct Cfg {
    pub allow_for_alignment: bool,
    /// `EnforcedStyleForExponentOperator: space`.
    pub exponent_space: bool,
    /// `EnforcedStyleForRationalLiterals: space`.
    pub rational_space: bool,
    /// `Layout/ExtraSpacing`'s `ForceEqualSignAlignment`.
    pub force_equal_sign_alignment: bool,
    /// `Layout/HashAlignment`'s `EnforcedHashRocketStyle` includes `table`.
    pub hash_table_style: bool,
    /// `target_ruby_version >= 3.0` (`on_match_pattern`).
    pub ruby30: bool,
}

impl super::NativeCop for SpaceAroundOperators {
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
        let truthy = |k: &str| cop_config.get(k).is_some_and(Value::truthy);
        let is_space = |k: &str| cop_config.get(k).and_then(Value::as_str) == Some("space");
        let extra = config.for_cop_owned("Layout/ExtraSpacing");
        let hash = config.for_cop_owned("Layout/HashAlignment");
        let hash_table_style = hash
            .get("EnforcedHashRocketStyle")
            .map(Value::to_array)
            .unwrap_or_default()
            .iter()
            .any(|v| v.as_str() == Some("table") && matches!(v, Value::Str(_)));
        Ok(Box::new(Cfg {
            allow_for_alignment: truthy("AllowForAlignment"),
            exponent_space: is_space("EnforcedStyleForExponentOperator"),
            rational_space: is_space("EnforcedStyleForRationalLiterals"),
            force_equal_sign_alignment: extra
                .get("ForceEqualSignAlignment")
                .is_some_and(Value::truthy),
            hash_table_style,
            ruby30: config.target_ruby_version() >= 3.0,
        }))
    }
}

impl super::ConfiguredCop for Cfg {
    fn investigate(&self, file: &FileContext<'_>) -> Vec<Offense> {
        check(file, self)
    }
}

/// Runs the cop over one file.
pub fn check(file: &FileContext<'_>, cfg: &Cfg) -> Vec<Offense> {
    let mut c = Checker {
        file,
        src: &file.source.raw,
        cfg,
        alignment: OnceCell::new(),
        comments: OnceCell::new(),
        seen: HashSet::new(),
        offenses: vec![],
    };
    c.visit(&file.parse.node());
    c.offenses
}

/// The `type` upstream passes to `check_operator`.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
enum Type {
    Sclass,
    Pair,
    If,
    Resbody,
    Send,
    Assignment,
    SpecialAsgn,
    Class,
    Binary,
    MatchPattern,
    MatchAlt,
    MatchAs,
}

/// What upstream reads off `right_operand`.
#[derive(Clone, Copy, Debug)]
struct Right {
    /// `right_operand.source_range`.
    range: Rng,
    /// `right_operand.rational_type?`.
    rational: bool,
    /// For a pair: `aligned_with_another_hash_rocket?(pair)`.
    rocket_aligned: bool,
}

fn rng(l: &Location<'_>) -> Rng {
    Rng {
        begin: l.start() as usize,
        end: l.end() as usize,
    }
}

fn right(node: &Node<'_>) -> Right {
    Right {
        range: rng(&node.location()),
        rational: node.as_rational_node().is_some(),
        rocket_aligned: false,
    }
}

/// Ruby's `\s`.
fn is_ws(b: u8) -> bool {
    matches!(b, b' ' | b'\t' | b'\n' | 0x0b | 0x0c | b'\r')
}

struct Checker<'a, 'c> {
    file: &'a FileContext<'c>,
    src: &'a [u8],
    cfg: &'a Cfg,
    alignment: OnceCell<Alignment<'a>>,
    /// `processed_source.comment_at_line`: line (1-based) -> column of the
    /// last comment that starts on it.
    comments: OnceCell<HashMap<usize, usize>>,
    seen: HashSet<(usize, usize)>,
    offenses: Vec<Offense>,
}

impl<'a, 'c> Checker<'a, 'c> {
    fn alignment(&self) -> &Alignment<'a> {
        self.alignment.get_or_init(|| Alignment::new(self.file))
    }

    fn line_col(&self, byte: usize) -> (usize, usize) {
        self.file.source.line_index().line_col(byte)
    }

    /// `range_with_surrounding_space(range)`: spaces and tabs, then
    /// newlines, on both sides; a CRLF is one newline of the buffer.
    fn with_space(&self, op: Rng) -> Rng {
        let s = self.src;
        let mut b = op.begin;
        while b > 0 && matches!(s[b - 1], b' ' | b'\t') {
            b -= 1;
        }
        while b > 0 && s[b - 1] == b'\n' {
            b -= 1;
            if b > 0 && s[b - 1] == b'\r' {
                b -= 1;
            }
        }
        let mut e = op.end;
        while e < s.len() && matches!(s[e], b' ' | b'\t') {
            e += 1;
        }
        loop {
            if s.get(e) == Some(&b'\n') {
                e += 1;
            } else if s.get(e) == Some(&b'\r') && s.get(e + 1) == Some(&b'\n') {
                e += 2;
            } else {
                break;
            }
        }
        Rng { begin: b, end: e }
    }

    /// `line_continuation_after?(range)`.
    fn line_continuation_after(&self, end: usize) -> bool {
        let s = self.src;
        s.get(end) == Some(&b'\\')
            && (s.get(end + 1) == Some(&b'\n')
                || (s.get(end + 1) == Some(&b'\r') && s.get(end + 2) == Some(&b'\n')))
    }

    fn comment_column(&self, line: usize) -> Option<usize> {
        self.comments
            .get_or_init(|| {
                let mut m = HashMap::new();
                for c in self.file.parse.comments() {
                    let (l, col) = self.line_col(c.location().start() as usize);
                    m.insert(l, col);
                }
                m
            })
            .get(&line)
            .copied()
    }

    fn check_operator(&mut self, ty: Type, op: Rng, right: Right) {
        let ws = self.with_space(op);
        let s = self.src;
        let ws_src = &s[ws.begin..ws.end];
        if ws_src.first() == Some(&b'\n') || ws_src.starts_with(b"\r\n") {
            return;
        }
        let op_line = self.line_col(op.begin).0;
        if let Some(col) = self.comment_column(op_line)
            && self.line_col(ws.end).1 == col
        {
            return;
        }
        let Some(msg) = self.offense_message(ty, op, ws, &right) else {
            return;
        };
        if !self.seen.insert((op.begin, op.end)) {
            return;
        }
        let (edits, corrector) = self.autocorrect(op, ws, &right);
        self.offenses.push(Offense {
            cop_name: COP_NAME.to_string(),
            severity: Severity::Convention,
            message: msg,
            begin: op.begin,
            end: op.end,
            correctable: true,
            edits,
            corrector,
            ..Default::default()
        });
    }

    fn op_text(&self, op: Rng) -> String {
        String::from_utf8_lossy(&self.src[op.begin..op.end]).into_owned()
    }

    fn offense_message(&self, ty: Type, op: Rng, ws: Rng, right: &Right) -> Option<String> {
        let op_src = &self.src[op.begin..op.end];
        let ws_src = &self.src[ws.begin..ws.end];
        if self.should_not_have_surrounding_space(op_src, right) {
            if ws == op {
                return None;
            }
            return Some(format!(
                "Space around operator `{}` detected.",
                self.op_text(op)
            ));
        }
        if self.missing_surrounding_space(ws, ws_src) {
            return Some(format!(
                "Surrounding space missing for operator `{}`.",
                self.op_text(op)
            ));
        }
        if self.excess_leading_space(ty, op, ws_src, right)
            || self.excess_trailing_space(right.range, ws_src)
        {
            return Some(format!(
                "Operator `{}` should be surrounded by a single space.",
                self.op_text(op)
            ));
        }
        None
    }

    fn missing_surrounding_space(&self, ws: Rng, ws_src: &[u8]) -> bool {
        let first = ws_src.first().is_some_and(|&b| is_ws(b));
        let last = ws_src.last().is_some_and(|&b| is_ws(b));
        if first && last && ws_src.len() >= 2 {
            return false;
        }
        !first || !self.line_continuation_after(ws.end)
    }

    fn excess_leading_space(&self, ty: Type, op: Rng, ws_src: &[u8], right: &Right) -> bool {
        if !self.cfg.allow_for_alignment || !ws_src.starts_with(b"  ") {
            return false;
        }
        let grouped = ty == Type::Assignment
            || (ty == Type::SpecialAsgn && self.cfg.force_equal_sign_alignment);
        if !grouped {
            // `!aligned?(type, operator, right_operand)`
            return !(self.alignment().aligned_with_operator(op)
                || (ty == Type::Pair && right.rocket_aligned));
        }
        let a = self.alignment();
        if a.aligned_with_preceding_equals_range(op) == EqualsAlignment::Yes {
            return false;
        }
        match a.aligned_with_subsequent_equals_range(op) {
            EqualsAlignment::None => false,
            sub => sub != EqualsAlignment::Yes,
        }
    }

    fn excess_trailing_space(&self, right: Rng, ws_src: &[u8]) -> bool {
        ws_src.ends_with(b"  ")
            && (!self.cfg.allow_for_alignment || !self.alignment().aligned_with_something(right))
    }

    fn space_around_slash_operator(&self, right: &Right) -> bool {
        !right.rational || self.cfg.rational_space
    }

    fn should_not_have_surrounding_space(&self, op_src: &[u8], right: &Right) -> bool {
        match op_src {
            b"**" => !self.cfg.exponent_space,
            b"/" => !self.space_around_slash_operator(right),
            _ => false,
        }
    }

    /// Upstream's `autocorrect`: a `replace` of the operator with its
    /// surrounding space (flat `edits`), except `enclose_operator_with_space`'s
    /// `insert_after(range, ' ')`, which is a [`Corrector`] insertion.
    fn autocorrect(&self, op: Rng, ws: Rng, right: &Right) -> (Vec<Edit>, Option<Corrector>) {
        let op_src = &self.src[op.begin..op.end];
        let ws_src = &self.src[ws.begin..ws.end];
        let replace = |text: Vec<u8>| {
            let edit = Edit {
                begin: ws.begin,
                end: ws.end,
                replacement: text,
                replacement_json: None,
            };
            (vec![edit], None)
        };
        if op_src == b"**" && !self.cfg.exponent_space {
            replace(b"**".to_vec())
        } else if op_src == b"/" && !self.space_around_slash_operator(right) {
            replace(b"/".to_vec())
        } else if ws_src.ends_with(b"\n") {
            replace([b" ", op_src, b"\n"].concat())
        } else if self.cfg.force_equal_sign_alignment && !ws_src.ends_with(b" ") {
            // `enclose_operator_with_space`: `insert_after(range, ' ')`.
            let mut c = Corrector::new(self.src.len());
            c.insert_after(ws.begin, ws.end, b" ".to_vec())
                .expect("the range is in the source");
            (Vec::new(), Some(c))
        } else {
            replace([b" ", op_src, b" "].concat())
        }
    }

    /// `on_pair` for the pairs of one hash.
    fn check_hash(&mut self, elements: &NodeList<'_>) {
        let pairs: Vec<_> = elements.iter().filter_map(|e| e.as_assoc_node()).collect();
        let rocket = |p: &ruby_prism::AssocNode<'_>| {
            p.operator_loc()
                .filter(|l| l.as_slice() == b"=>")
                .map(|l| rng(&l))
        };
        if !pairs.iter().any(|p| rocket(p).is_some()) {
            return;
        }
        if self.cfg.hash_table_style && !self.pairs_on_same_line(&pairs) {
            return;
        }
        // `hash_rocket_columns(hash_node)`.
        let mut columns: HashMap<usize, usize> = HashMap::new();
        for p in &pairs {
            if let Some(op) = rocket(p) {
                *columns.entry(self.line_col(op.begin).1).or_default() += 1;
            }
        }
        for p in &pairs {
            let Some(op) = rocket(p) else {
                continue;
            };
            let col = self.line_col(op.begin).1;
            let r = Right {
                range: rng(&p.location()),
                rational: false,
                rocket_aligned: columns.get(&col).is_some_and(|&n| n > 1),
            };
            self.check_operator(Type::Pair, op, r);
        }
    }

    /// `HashNode#pairs_on_same_line?`.
    fn pairs_on_same_line(&self, pairs: &[ruby_prism::AssocNode<'_>]) -> bool {
        let lines = |p: &ruby_prism::AssocNode<'_>| {
            let l = p.location();
            (
                self.line_col(l.start() as usize).0,
                self.line_col(l.end() as usize).0,
            )
        };
        pairs.windows(2).any(|w| {
            let (f1, l1) = lines(&w[0]);
            let (f2, l2) = lines(&w[1]);
            l1 == f2 || f1 == l2
        })
    }

    fn check_call(&mut self, node: &ruby_prism::CallNode<'_>) {
        // `on_csend` is not aliased.
        if node.is_safe_navigation() {
            return;
        }
        let name = node.name();
        let name = name.as_slice();
        let first_arg = node.arguments().and_then(|a| a.arguments().iter().next());
        // rational_literal?: `(send (int _) :/ (rational _))`
        if name == b"/"
            && node
                .receiver()
                .is_some_and(|r| r.as_integer_node().is_some())
            && node.block().is_none()
            && node.arguments().is_some_and(|a| {
                let mut it = a.arguments().iter();
                it.next().is_some_and(|n| n.as_rational_node().is_some()) && it.next().is_none()
            })
        {
            return;
        }
        if let Some(eq) = node.equal_loc() {
            // on_setter_method
            if let Some(arg) = first_arg {
                self.check_operator(Type::SpecialAsgn, rng(&eq), right(&arg));
            }
            return;
        }
        let Some(selector) = node.message_loc() else {
            return;
        };
        if !OPERATOR_METHODS.contains(&name) || IRREGULAR_METHODS.contains(&name) {
            return;
        }
        // unary_operation?
        if selector.start() == node.location().start() {
            return;
        }
        if node
            .call_operator_loc()
            .is_some_and(|l| matches!(l.as_slice(), b"." | b"::"))
        {
            return;
        }
        if let Some(arg) = first_arg {
            self.check_operator(Type::Send, rng(&selector), right(&arg));
        }
    }
}

/// rubocop-ast's `OPERATOR_METHODS`.
const OPERATOR_METHODS: &[&[u8]] = &[
    b"|", b"^", b"&", b"<=>", b"==", b"===", b"=~", b">", b">=", b"<", b"<=", b"<<", b">>", b"+",
    b"-", b"*", b"/", b"%", b"**", b"~", b"+@", b"-@", b"!@", b"~@", b"[]", b"[]=", b"!", b"!=",
    b"!~", b"`",
];

/// `IRREGULAR_METHODS`.
const IRREGULAR_METHODS: &[&[u8]] = &[b"[]", b"!", b"[]="];

/// `on_assignment` for a write node: `(operator_loc, value)`.
macro_rules! assignment {
    ($($visit:ident, $ty:ident, $default:ident, $kind:ident, $op:ident;)*) => {
        $(
            fn $visit(&mut self, node: &ruby_prism::$ty<'pr>) {
                self.check_operator(Type::$kind, rng(&node.$op()), right(&node.value()));
                ruby_prism::$default(self, node);
            }
        )*
    };
}

impl<'pr> Visit<'pr> for Checker<'_, '_> {
    fn visit_singleton_class_node(&mut self, node: &ruby_prism::SingletonClassNode<'pr>) {
        let n = node.as_node();
        self.check_operator(Type::Sclass, rng(&node.operator_loc()), right(&n));
        ruby_prism::visit_singleton_class_node(self, node);
    }

    fn visit_hash_node(&mut self, node: &ruby_prism::HashNode<'pr>) {
        self.check_hash(&node.elements());
        ruby_prism::visit_hash_node(self, node);
    }

    fn visit_keyword_hash_node(&mut self, node: &ruby_prism::KeywordHashNode<'pr>) {
        self.check_hash(&node.elements());
        ruby_prism::visit_keyword_hash_node(self, node);
    }

    fn visit_if_node(&mut self, node: &ruby_prism::IfNode<'pr>) {
        // `ternary?`
        if node.if_keyword_loc().is_none()
            && let Some(question) = node.then_keyword_loc()
            && question.as_slice() == b"?"
        {
            let first =
                |s: Option<ruby_prism::StatementsNode<'pr>>| s.and_then(|s| s.body().iter().next());
            if let Some(b) = first(node.statements()) {
                self.check_operator(Type::If, rng(&question), right(&b));
            }
            if let Some(e) = node.subsequent().and_then(|s| s.as_else_node())
                && let Some(b) = first(e.statements())
            {
                self.check_operator(Type::If, rng(&e.else_keyword_loc()), right(&b));
            }
        }
        ruby_prism::visit_if_node(self, node);
    }

    fn visit_rescue_node(&mut self, node: &ruby_prism::RescueNode<'pr>) {
        if let Some(op) = node.operator_loc()
            && let Some(r) = node.reference()
        {
            self.check_operator(Type::Resbody, rng(&op), right(&r));
        }
        ruby_prism::visit_rescue_node(self, node);
    }

    fn visit_call_node(&mut self, node: &ruby_prism::CallNode<'pr>) {
        self.check_call(node);
        ruby_prism::visit_call_node(self, node);
    }

    fn visit_match_write_node(&mut self, node: &ruby_prism::MatchWriteNode<'pr>) {
        // `match_with_lvasgn` in Parser: its `=~` is not a `send`.
        let call = node.call();
        if let Some(r) = call.receiver() {
            self.visit(&r);
        }
        if let Some(a) = call.arguments() {
            self.visit_arguments_node(&a);
        }
    }

    assignment! {
        visit_local_variable_write_node, LocalVariableWriteNode, visit_local_variable_write_node, Assignment, operator_loc;
        visit_instance_variable_write_node, InstanceVariableWriteNode, visit_instance_variable_write_node, Assignment, operator_loc;
        visit_class_variable_write_node, ClassVariableWriteNode, visit_class_variable_write_node, Assignment, operator_loc;
        visit_global_variable_write_node, GlobalVariableWriteNode, visit_global_variable_write_node, Assignment, operator_loc;
        visit_constant_write_node, ConstantWriteNode, visit_constant_write_node, Assignment, operator_loc;
        visit_constant_path_write_node, ConstantPathWriteNode, visit_constant_path_write_node, Assignment, operator_loc;
        visit_multi_write_node, MultiWriteNode, visit_multi_write_node, Assignment, operator_loc;
        visit_local_variable_or_write_node, LocalVariableOrWriteNode, visit_local_variable_or_write_node, Assignment, operator_loc;
        visit_instance_variable_or_write_node, InstanceVariableOrWriteNode, visit_instance_variable_or_write_node, Assignment, operator_loc;
        visit_class_variable_or_write_node, ClassVariableOrWriteNode, visit_class_variable_or_write_node, Assignment, operator_loc;
        visit_global_variable_or_write_node, GlobalVariableOrWriteNode, visit_global_variable_or_write_node, Assignment, operator_loc;
        visit_constant_or_write_node, ConstantOrWriteNode, visit_constant_or_write_node, Assignment, operator_loc;
        visit_constant_path_or_write_node, ConstantPathOrWriteNode, visit_constant_path_or_write_node, Assignment, operator_loc;
        visit_call_or_write_node, CallOrWriteNode, visit_call_or_write_node, Assignment, operator_loc;
        visit_index_or_write_node, IndexOrWriteNode, visit_index_or_write_node, Assignment, operator_loc;
        visit_local_variable_and_write_node, LocalVariableAndWriteNode, visit_local_variable_and_write_node, Assignment, operator_loc;
        visit_instance_variable_and_write_node, InstanceVariableAndWriteNode, visit_instance_variable_and_write_node, Assignment, operator_loc;
        visit_class_variable_and_write_node, ClassVariableAndWriteNode, visit_class_variable_and_write_node, Assignment, operator_loc;
        visit_global_variable_and_write_node, GlobalVariableAndWriteNode, visit_global_variable_and_write_node, Assignment, operator_loc;
        visit_constant_and_write_node, ConstantAndWriteNode, visit_constant_and_write_node, Assignment, operator_loc;
        visit_constant_path_and_write_node, ConstantPathAndWriteNode, visit_constant_path_and_write_node, Assignment, operator_loc;
        visit_call_and_write_node, CallAndWriteNode, visit_call_and_write_node, Assignment, operator_loc;
        visit_index_and_write_node, IndexAndWriteNode, visit_index_and_write_node, Assignment, operator_loc;
        visit_local_variable_operator_write_node, LocalVariableOperatorWriteNode, visit_local_variable_operator_write_node, SpecialAsgn, binary_operator_loc;
        visit_instance_variable_operator_write_node, InstanceVariableOperatorWriteNode, visit_instance_variable_operator_write_node, SpecialAsgn, binary_operator_loc;
        visit_class_variable_operator_write_node, ClassVariableOperatorWriteNode, visit_class_variable_operator_write_node, SpecialAsgn, binary_operator_loc;
        visit_global_variable_operator_write_node, GlobalVariableOperatorWriteNode, visit_global_variable_operator_write_node, SpecialAsgn, binary_operator_loc;
        visit_constant_operator_write_node, ConstantOperatorWriteNode, visit_constant_operator_write_node, SpecialAsgn, binary_operator_loc;
        visit_constant_path_operator_write_node, ConstantPathOperatorWriteNode, visit_constant_path_operator_write_node, SpecialAsgn, binary_operator_loc;
        visit_call_operator_write_node, CallOperatorWriteNode, visit_call_operator_write_node, SpecialAsgn, binary_operator_loc;
        visit_index_operator_write_node, IndexOperatorWriteNode, visit_index_operator_write_node, SpecialAsgn, binary_operator_loc;
    }

    fn visit_class_node(&mut self, node: &ruby_prism::ClassNode<'pr>) {
        if let Some(op) = node.inheritance_operator_loc()
            && let Some(sup) = node.superclass()
        {
            self.check_operator(Type::Class, rng(&op), right(&sup));
        }
        ruby_prism::visit_class_node(self, node);
    }

    fn visit_def_node(&mut self, node: &ruby_prism::DefNode<'pr>) {
        // `endless?`
        if node.end_keyword_loc().is_none()
            && let Some(eq) = node.equal_loc()
            && let Some(body) = node.body()
        {
            self.check_operator(Type::Assignment, rng(&eq), right(&body));
        }
        ruby_prism::visit_def_node(self, node);
    }

    fn visit_and_node(&mut self, node: &ruby_prism::AndNode<'pr>) {
        self.check_operator(
            Type::Binary,
            rng(&node.operator_loc()),
            right(&node.right()),
        );
        ruby_prism::visit_and_node(self, node);
    }

    fn visit_or_node(&mut self, node: &ruby_prism::OrNode<'pr>) {
        self.check_operator(
            Type::Binary,
            rng(&node.operator_loc()),
            right(&node.right()),
        );
        ruby_prism::visit_or_node(self, node);
    }

    fn visit_match_required_node(&mut self, node: &ruby_prism::MatchRequiredNode<'pr>) {
        if self.cfg.ruby30 {
            let n = node.as_node();
            self.check_operator(Type::MatchPattern, rng(&node.operator_loc()), right(&n));
        }
        ruby_prism::visit_match_required_node(self, node);
    }

    fn visit_alternation_pattern_node(&mut self, node: &ruby_prism::AlternationPatternNode<'pr>) {
        let n = node.as_node();
        self.check_operator(Type::MatchAlt, rng(&node.operator_loc()), right(&n));
        ruby_prism::visit_alternation_pattern_node(self, node);
    }

    fn visit_capture_pattern_node(&mut self, node: &ruby_prism::CapturePatternNode<'pr>) {
        let n = node.as_node();
        self.check_operator(Type::MatchAs, rng(&node.operator_loc()), right(&n));
        ruby_prism::visit_capture_pattern_node(self, node);
    }
}

#[cfg(test)]
mod tests;
