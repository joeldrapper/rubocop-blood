//! `Style/TallyMethod`, matched directly on Prism's AST.
//!
//! Upstream (rubocop 1.92.3, minimum target Ruby 2.7, which the runner
//! enforces) has `on_send`/`on_csend` for `each_with_object` and
//! `transform_values`:
//!
//! * `each_with_object`: the call's literal block (`node.block_node`) must be
//!   `(block (call _ :each_with_object (send (const {nil? cbase} :Hash) :new
//!   (int 0))) (args (arg _e) (arg _h)) (op_asgn (send (lvar _h) :[] (lvar
//!   _e)) :+ (int 1)))` or the `numblock` with `_2[_1] += 1` (highest
//!   parameter `_2`). The named wildcards unify. In Prism: exactly one
//!   argument, a non-`&.` `Hash.new`/`::Hash.new` call with one
//!   `IntegerNode` 0 and no block; block parameters of exactly two plain
//!   required names (an implicit rest `|a, b,|` adds no Parser child; block
//!   locals, optionals, splats, destructuring do); a body of one
//!   `IndexOperatorWriteNode` `h[e] += 1` (no `&.`, one argument, no block
//!   argument, `IntegerNode` 1). An `itblock` never matches.
//! * `transform_values`: either `(call G :transform_values (block_pass (sym
//!   {:count :size :length})))`, or a literal block on an argument-less
//!   `transform_values` whose body is `(send (lvar v) {:count :size
//!   :length})` with `v` the block's single plain parameter, `_1` of a
//!   `numblock` (highest `_1`) or `it` of an `itblock`. `G` is
//!   `(call _ :group_by (block_pass (sym :itself)))` or an argument-less
//!   `group_by` with an identity literal block (`|x| x`, `_1`, `it`); the
//!   block-pass form of `transform_values` takes only the identity block form
//!   or `&:itself`. `it` makes an `itblock` only for target Ruby >= 3.4
//!   (older parsers read it as a method call in an argument-less block).
//!
//! Under parser_whitequark a spaced sign folds into the literal (`Hash.new(+
//! 0)`, `h[e] += + 1` hold `(int 0)`, `(int 1)`), where Prism has a
//! `-@`/`+@` CallNode (`util::signed_numeric`).
//!
//! The offense is on the `each_with_object`/`group_by` selector, and the
//! correction (one `replace`) turns everything from that selector to the end
//! of the outer call (its block included) into `tally`.

use crate::offense::{Edit, Offense, Severity};
use ruby_prism::{BlockNode, CallNode, Node, Visit};

use super::util::is_global_const;

pub const COP_NAME: &str = "Style/TallyMethod";

const MSG_EACH_WITH_OBJECT: &str = "Use `tally` instead of `each_with_object`.";
const MSG_GROUP_BY: &str = "Use `tally` instead of `group_by` and `transform_values`.";
const COUNTING_METHODS: &[&[u8]] = &[b"count", b"size", b"length"];

/// This cop's entry ([`super::Cop`]).
pub const COP: super::Cop = super::Cop {
    status: super::Status::Verified,
    native: Some(&TallyMethod),
    notes: "0 diffs: spec corpus, 10 corpus variants (copdiff + difftest --only), -a/-A corpus and \
            spec mini corpus, fixtures (~110 shapes) at TargetRubyVersion 2.6/2.7/3.3/3.4 for \
            each_with_object/group_by forms, csend, ::Hash, int spellings, numblock/itblock, \
            procarg/mlhs/locals/rest params, heredocs, CRLF, iso-8859-1, directives, \
            Safe: true -a",
};

/// The native-cop hook ([`super::NativeCop`]).
pub struct TallyMethod;

struct Configured {
    /// Target Ruby >= 3.4: `it` makes an `itblock`.
    ruby34: bool,
    /// parser_whitequark: spaced signs fold into numeric literals.
    whitequark: bool,
}

impl super::NativeCop for TallyMethod {
    fn name(&self) -> &'static str {
        COP_NAME
    }

    fn configure(
        &self,
        _cop_config: &crate::config::CopConfig,
        config: &crate::config::Config,
    ) -> Result<Box<dyn super::ConfiguredCop>, String> {
        Ok(Box::new(Configured {
            ruby34: config.target_ruby_version() >= 3.4,
            whitequark: config.parser_engine() == "parser_whitequark",
        }))
    }

    fn native_autocorrect(&self) -> bool {
        true
    }
}

impl super::ConfiguredCop for Configured {
    fn investigate(&self, file: &super::FileContext<'_>) -> Vec<Offense> {
        check(&file.parse.node(), self.ruby34, self.whitequark)
    }
}

pub fn check(root: &Node<'_>, ruby34: bool, whitequark: bool) -> Vec<Offense> {
    let mut v = Checker {
        ruby34,
        whitequark,
        offenses: vec![],
    };
    v.visit(root);
    v.offenses
}

struct Checker {
    ruby34: bool,
    whitequark: bool,
    offenses: Vec<Offense>,
}

/// Parser's flavour of a Prism block, from its parameters.
enum Params<'a> {
    /// A `block` whose `args` are exactly these plain `arg` names.
    Args(Vec<&'a [u8]>),
    /// A `numblock` with this highest parameter.
    Num(u8),
    /// An `itblock`.
    It,
    /// Anything else (other `args` children, or `it` before Ruby 3.4).
    Other,
}

/// `(int want)`; `whitequark` folds a spaced sign into the literal.
fn int_is(node: &Node<'_>, want: u32, whitequark: bool) -> bool {
    let mut negate = false;
    let folded = node.as_call_node().filter(|_| whitequark).and_then(|sign| {
        negate = sign.name().as_slice() == b"-@";
        super::util::signed_numeric(&sign)
    });
    let Some(i) = folded.as_ref().unwrap_or(node).as_integer_node() else {
        return false;
    };
    let value = i.value();
    let (neg, digits) = value.to_u32_digits();
    let neg = neg != negate;
    let mut digits = digits.to_vec();
    while digits.last() == Some(&0) {
        digits.pop();
    }
    if want == 0 {
        digits.is_empty()
    } else {
        !neg && digits == [want]
    }
}

fn lvar_name<'a>(node: &Node<'a>) -> Option<&'a [u8]> {
    node.as_local_variable_read_node()
        .map(|l| l.name().as_slice())
}

fn sym_is(node: &Node<'_>, names: &[&[u8]]) -> bool {
    node.as_symbol_node()
        .is_some_and(|s| names.contains(&s.unescaped()))
}

/// The call's only Parser argument is `(block_pass (sym name))`.
fn block_pass_sym(call: &CallNode<'_>, names: &[&[u8]]) -> bool {
    call.arguments().is_none()
        && call
            .block()
            .and_then(|b| b.as_block_argument_node())
            .and_then(|b| b.expression())
            .is_some_and(|e| sym_is(&e, names))
}

/// The block's body when it is a single statement.
fn single_body<'pr>(block: &BlockNode<'pr>) -> Option<Node<'pr>> {
    let stmts = block.body()?.as_statements_node()?;
    let body = stmts.body();
    if body.len() != 1 {
        return None;
    }
    body.iter().next()
}

impl Checker {
    fn params<'a>(&self, block: &BlockNode<'a>) -> Params<'a> {
        let Some(p) = block.parameters() else {
            return Params::Args(vec![]);
        };
        if let Some(n) = p.as_numbered_parameters_node() {
            return Params::Num(n.maximum());
        }
        if p.as_it_parameters_node().is_some() {
            return if self.ruby34 {
                Params::It
            } else {
                Params::Args(vec![])
            };
        }
        let Some(bp) = p.as_block_parameters_node() else {
            return Params::Other;
        };
        if bp.locals().iter().next().is_some() {
            return Params::Other;
        }
        let Some(ps) = bp.parameters() else {
            return Params::Args(vec![]);
        };
        let rest_ok = ps
            .rest()
            .is_none_or(|r| r.as_implicit_rest_node().is_some());
        if !rest_ok
            || ps.optionals().iter().next().is_some()
            || ps.posts().iter().next().is_some()
            || ps.keywords().iter().next().is_some()
            || ps.keyword_rest().is_some()
            || ps.block().is_some()
        {
            return Params::Other;
        }
        let mut names = vec![];
        for r in ps.requireds().iter() {
            match r.as_required_parameter_node() {
                Some(r) => names.push(r.name().as_slice()),
                None => return Params::Other,
            }
        }
        Params::Args(names)
    }

    /// `(block (call _ :group_by) (args (arg _x)) (lvar _x))`, the
    /// `numblock` with `_1`, or the `itblock` with `it`: an argument-less
    /// `group_by` with an identity literal block.
    fn identity_group_by(&self, call: &CallNode<'_>) -> bool {
        if call.name().as_slice() != b"group_by" || call.arguments().is_some() {
            return false;
        }
        let Some(block) = call.block().and_then(|b| b.as_block_node()) else {
            return false;
        };
        let Some(body) = single_body(&block) else {
            return false;
        };
        match self.params(&block) {
            Params::Args(names) => names.len() == 1 && lvar_name(&body) == Some(names[0]),
            Params::Num(1) => lvar_name(&body) == Some(b"_1"),
            Params::It => body.as_it_local_variable_read_node().is_some(),
            _ => false,
        }
    }

    /// `(call _ :group_by (block_pass (sym :itself)))`.
    fn itself_group_by(call: &CallNode<'_>) -> bool {
        call.name().as_slice() == b"group_by" && block_pass_sym(call, &[b"itself"])
    }

    fn on_call(&mut self, call: &CallNode<'_>) {
        match call.name().as_slice() {
            b"each_with_object" => self.check_each_with_object(call),
            b"transform_values" => self.check_transform_values(call),
            _ => {}
        }
    }

    fn check_each_with_object(&mut self, call: &CallNode<'_>) {
        let Some(block) = call.block().and_then(|b| b.as_block_node()) else {
            return;
        };
        if !hash_new_zero_arg(call, self.whitequark) {
            return;
        }
        let Some(body) = single_body(&block) else {
            return;
        };
        let (elem, hash): (&[u8], &[u8]) = match self.params(&block) {
            Params::Args(names) if names.len() == 2 => (names[0], names[1]),
            Params::Num(2) => (b"_1", b"_2"),
            _ => return,
        };
        let Some(w) = body.as_index_operator_write_node() else {
            return;
        };
        if w.is_safe_navigation()
            || w.binary_operator().as_slice() != b"+"
            || w.block().is_some()
            || !int_is(&w.value(), 1, self.whitequark)
            || w.receiver().as_ref().and_then(lvar_name) != Some(hash)
        {
            return;
        }
        let Some(args) = w.arguments() else {
            return;
        };
        let args = args.arguments();
        if args.len() != 1 || lvar_name(&args.iter().next().unwrap()) != Some(elem) {
            return;
        }
        self.add(call, call, MSG_EACH_WITH_OBJECT);
    }

    fn check_transform_values(&mut self, call: &CallNode<'_>) {
        let Some(recv) = call.receiver().and_then(|r| r.as_call_node()) else {
            return;
        };
        if block_pass_sym(call, COUNTING_METHODS) {
            if Self::itself_group_by(&recv) || self.identity_group_by(&recv) {
                self.add(&recv, call, MSG_GROUP_BY);
            }
            return;
        }
        if call.arguments().is_some() {
            return;
        }
        let Some(block) = call.block().and_then(|b| b.as_block_node()) else {
            return;
        };
        if !(Self::itself_group_by(&recv) || self.identity_group_by(&recv)) {
            return;
        }
        let Some(body) = single_body(&block) else {
            return;
        };
        let Some(count) = body.as_call_node() else {
            return;
        };
        if count.is_safe_navigation()
            || !COUNTING_METHODS.contains(&count.name().as_slice())
            || count.arguments().is_some()
            || count.block().is_some()
        {
            return;
        }
        let Some(v) = count.receiver() else {
            return;
        };
        let ok = match self.params(&block) {
            Params::Args(names) => names.len() == 1 && lvar_name(&v) == Some(names[0]),
            Params::Num(1) => lvar_name(&v) == Some(b"_1"),
            Params::It => v.as_it_local_variable_read_node().is_some(),
            _ => false,
        };
        if ok {
            self.add(&recv, call, MSG_GROUP_BY);
        }
    }

    /// The offense on `start`'s selector; the correction replaces from there
    /// to the end of `end` (a Prism call spans its block, as the Parser
    /// `block` or block-pass `send` upstream ends at).
    fn add(&mut self, start: &CallNode<'_>, end: &CallNode<'_>, msg: &str) {
        let Some(sel) = start.message_loc() else {
            return;
        };
        let begin = sel.start() as usize;
        self.offenses.push(Offense {
            cop_name: COP_NAME.to_string(),
            severity: Severity::Convention,
            message: msg.to_string(),
            begin,
            end: sel.end() as usize,
            correctable: true,
            edits: vec![Edit {
                begin,
                end: end.location().end() as usize,
                replacement: b"tally".to_vec(),
                replacement_json: None,
            }],
            ..Default::default()
        });
    }
}

/// The call's only Parser argument is `(send (const {nil? cbase} :Hash) :new
/// (int 0))`.
fn hash_new_zero_arg(call: &CallNode<'_>, whitequark: bool) -> bool {
    let Some(args) = call.arguments() else {
        return false;
    };
    let args = args.arguments();
    if args.len() != 1 {
        return false;
    }
    let Some(new) = args.iter().next().unwrap().as_call_node() else {
        return false;
    };
    if new.name().as_slice() != b"new" || new.is_safe_navigation() || new.block().is_some() {
        return false;
    }
    if !new
        .receiver()
        .is_some_and(|r| is_global_const(&r, &[b"Hash"]))
    {
        return false;
    }
    let Some(nargs) = new.arguments() else {
        return false;
    };
    let nargs = nargs.arguments();
    nargs.len() == 1 && int_is(&nargs.iter().next().unwrap(), 0, whitequark)
}

impl<'pr> Visit<'pr> for Checker {
    fn visit_call_node(&mut self, node: &CallNode<'pr>) {
        self.on_call(node);
        ruby_prism::visit_call_node(self, node);
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    fn run(src: &str, ruby34: bool) -> Vec<(String, String)> {
        run_engine(src, ruby34, false)
    }

    fn run_engine(src: &str, ruby34: bool, whitequark: bool) -> Vec<(String, String)> {
        let result = ruby_prism::parse(src.as_bytes());
        assert!(result.errors().next().is_none(), "syntax error in {src:?}");
        check(&result.node(), ruby34, whitequark)
            .into_iter()
            .map(|o| {
                let e = &o.edits[0];
                let mut out = src.as_bytes()[..e.begin].to_vec();
                out.extend_from_slice(&e.replacement);
                out.extend_from_slice(&src.as_bytes()[e.end..]);
                (
                    src[o.begin..o.end].to_string(),
                    String::from_utf8(out).unwrap(),
                )
            })
            .collect()
    }

    fn one(src: &str, sel: &str, fixed: &str) {
        assert_eq!(
            run(src, true),
            vec![(sel.to_string(), fixed.to_string())],
            "{src}"
        );
    }

    fn none(src: &str) {
        assert!(run(src, true).is_empty(), "{src}");
    }

    #[test]
    fn spaced_signs_fold_under_whitequark() {
        for src in [
            "a.each_with_object(Hash.new(+ 0)) { |i, c| c[i] += + 1 }",
            "a.each_with_object(Hash.new(- 0)) { |i, c| c[i] += 1 }",
        ] {
            assert_eq!(run_engine(src, false, true).len(), 1, "{src}");
            assert!(run_engine(src, false, false).is_empty(), "{src}");
        }
        let neg = "a.each_with_object(Hash.new(0)) { |i, c| c[i] += - 1 }";
        assert!(run_engine(neg, false, true).is_empty());
    }

    #[test]
    fn offenses() {
        one(
            "a.each_with_object(Hash.new(0)) { |i, c| c[i] += 1 }",
            "each_with_object",
            "a.tally",
        );
        one(
            "a&.each_with_object(::Hash.new(0)) { |i, c,| c[i] += 1 }",
            "each_with_object",
            "a&.tally",
        );
        one(
            "each_with_object(Hash.new(0)) { _2[_1] += 1 }",
            "each_with_object",
            "tally",
        );
        one(
            "a.group_by(&:itself).transform_values(&:size)",
            "group_by",
            "a.tally",
        );
        one(
            "a&.group_by { |x| x }&.transform_values(&:count)",
            "group_by",
            "a&.tally",
        );
        one(
            "a.group_by { _1 }.transform_values { it.length }",
            "group_by",
            "a.tally",
        );
        one(
            "a.group_by { it }.transform_values do |v| v.count() end",
            "group_by",
            "a.tally",
        );
    }

    #[test]
    fn no_offenses() {
        none("a.each_with_object(Hash.new(0)) { |i, c| i[c] += 1 }");
        none("a.each_with_object(Hash.new(0)) { |i, c; d| c[i] += 1 }");
        none("a.each_with_object(Hash.new(0)) { |i, c| c[i] += 2 }");
        none("a.each_with_object(Hash&.new(0)) { |i, c| c[i] += 1 }");
        none("a.each_with_object(Hash.new(0)) { it[0] += 1 }");
        none("a.group_by(&:name).transform_values(&:count)");
        none("a.group_by { |x| x }.transform_values { |v| v&.count }");
        none("a.group_by { |x| x }.transform_values { |v| v.count(1) }");
        none("(a.group_by(&:itself)).transform_values(&:count)");
        assert!(run("a.group_by { it }.transform_values(&:count)", false).is_empty());
    }
}
