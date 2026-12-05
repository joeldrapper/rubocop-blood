//! `Lint/DuplicateBranch`, matched on Prism's AST.
//!
//! Upstream (rubocop 1.92.3) `on_if` (outermost conditionals only, not
//! `elsif`), `on_case`, `on_case_match` and `on_rescue` take the node's
//! `branches.compact` and report each branch that a `Set` (`hash`/`eql?`)
//! of the previously considered branches already holds.
//!
//! * `branches`: an `if` gives its body, then (an `elsif` chain flattened)
//!   each `elsif` body and the `else` body; `unless` (Parser swaps the
//!   branches) its `else` body, then its body; a ternary its two branches;
//!   `case`/`case ... in` each `when`/`in` body, then the `else` body;
//!   `rescue` each `rescue` body, then the `else` body. A body of several
//!   statements is a Parser `begin`. `x rescue y` has one branch only.
//! * Equality is the Parser AST from
//!   [`parser_eq`](super::style_redundant_self_assignment::parser_eq),
//!   compared as `eql?` (a `complex` literal's imaginary part by class too),
//!   with parser_whitequark's stale `hash` of a dedented `<<~` heredoc
//!   (`util::ParserEq`'s `stale_heredoc_hash`). A source in another
//!   encoding is walked as Parser's UTF-8 buffer, so a literal `é` and
//!   `"\u00e9"` are equal and `"\xE9"` differs from both.
//!   The Parser gem makes a non-ASCII value with a `\u` escape UTF-8 in a
//!   binary source, so it is not `eql?` to the same bytes made otherwise.
//! * The offense: an `else` body is the `else` keyword (of the innermost
//!   `if`/`elsif`, `unless`, `case`, `rescue`), but a ternary's else branch
//!   is the branch itself; any other body is its parent: the `if`/`unless`
//!   node, an `elsif` node (Parser: from `elsif` to the end of its last
//!   branch, or its `else`/`then` keyword or condition), a
//!   `when`/`in`/`rescue` clause (from its keyword to the end of its body).
//! * `IgnoreLiteralBranches`: skip a branch that is `literal?` but not an
//!   `xstr` and is a basic literal or whose descendants all are basic
//!   literals, `pair`s or (with `IgnoreConstantBranches`) `const`s.
//! * `IgnoreConstantBranches`: skip a `const` branch (`__ENCODING__` is one).
//! * `IgnoreDuplicateElseBranch`: with more than two branches, skip the last
//!   one when its parent has `else?`: for an `if`/`elsif` that is having an
//!   `else` *or another `elsif`* clause (Parser's `loc.else`), so a last
//!   body followed only by empty `elsif`/`else` clauses is skipped too; a
//!   `when`/`in`/`rescue` body's parent has no `else?`.

use super::style_redundant_self_assignment::parser_eq::{self, Val};
use super::util::{ParserEq, offense};
use crate::config::{Config, CopConfig};
use crate::offense::{Offense, Severity};
use ruby_prism::{
    BeginNode, CaseMatchNode, CaseNode, ElseNode, IfNode, Node, StatementsNode, UnlessNode, Visit,
};
use std::collections::HashSet;

pub const COP_NAME: &str = "Lint/DuplicateBranch";
const MSG: &str = "Duplicate branch body detected.";

pub const COP: super::Cop = super::Cop {
    status: super::Status::Verified,
    native: Some(&DuplicateBranch),
    notes: "zero diffs: spec corpus, 5 repos src/default, the rubocop spec suite, each of IgnoreLiteralBranches/IgnoreConstantBranches/IgnoreDuplicateElseBranch and all on the default repos, all 8 option combinations on adversarial inputs under Ruby 2.7 and 3.4 (if/elsif/unless/ternary/case/in/rescue, comments, whitespace, heredocs, literals, consts, __FILE__, &., numblock/itblock, anonymous forwarding, CRLF, Latin-1, Shift_JIS, EUC-JP, binary); no autocorrect upstream",
};

pub struct DuplicateBranch;

pub struct Cfg {
    ignore_literal: bool,
    ignore_constant: bool,
    ignore_duplicate_else: bool,
    engine: parser_eq::Engine,
    whitequark: bool,
}

impl super::NativeCop for DuplicateBranch {
    fn name(&self) -> &'static str {
        COP_NAME
    }

    fn configure(
        &self,
        cop_config: &CopConfig,
        config: &Config,
    ) -> Result<Box<dyn super::ConfiguredCop>, String> {
        // `cop_config.fetch(key, false)`, used for its truthiness.
        let fetch = |k: &str| cop_config.get(k).is_some_and(|v| v.truthy());
        Ok(Box::new(Cfg {
            ignore_literal: fetch("IgnoreLiteralBranches"),
            ignore_constant: fetch("IgnoreConstantBranches"),
            ignore_duplicate_else: fetch("IgnoreDuplicateElseBranch"),
            engine: parser_eq::Engine::from_config(config),
            whitequark: config.parser_engine() == "parser_whitequark",
        }))
    }
}

impl super::ConfiguredCop for Cfg {
    fn investigate(&self, file: &super::FileContext<'_>) -> Vec<Offense> {
        use std::os::unix::ffi::OsStrExt;
        let path = file.path.as_os_str().as_bytes();
        let enc = file.source.encoding();
        // Parser transcodes a source that is neither UTF-8 nor binary to
        // UTF-8 before lexing: a literal `é` becomes `"\u00e9"`'s bytes,
        // while an escape's bytes (`"\xE9"`) stay. Walk Prism's parse of
        // Parser's buffer (the encoding locked to UTF-8) and map offsets back.
        let transcoded = enc.transcodes() && !enc.is_binary() && enc.name != "UTF-8";
        let buffer = transcoded.then(|| file.source.buffer_source()).flatten();
        let opts = ruby_prism::Options::default()
            .encoding("UTF-8")
            .encoding_locked(true)
            .build();
        let reparse = buffer
            .as_ref()
            .map(|(b, _)| ruby_prism::parse_with_options(b, &opts));
        let (src, root): (&[u8], _) = match (&buffer, &reparse) {
            (Some((b, _)), Some(r)) => (b, r.node()),
            _ => (&file.source.raw, file.parse.node()),
        };
        let mut w = Walker {
            cfg: self,
            src,
            eq: parser_eq::Options {
                source: src,
                path,
                engine: self.engine,
                forwarding: 0,
            },
            stale: self.whitequark.then_some(ParserEq {
                src,
                file_path: Some(path),
                fold_signed_numeric: true,
                stale_heredoc_hash: true,
                legacy_static_regexp: false,
                it_blocks: crate::cops::util::parser_it_blocks(file.config),
                transcoded: false,
            }),
            u_escapes: self.whitequark && enc.is_binary(),
            reported: HashSet::new(),
            offenses: vec![],
        };
        w.visit(&root);
        if let Some((_, map)) = &buffer {
            for o in &mut w.offenses {
                (o.begin, o.end) = (map[o.begin] as usize, map[o.end] as usize);
            }
        }
        w.offenses
    }
}

/// One non-nil branch of a branching statement.
struct Branch<'pr> {
    /// The body (a `StatementsNode`).
    node: Node<'pr>,
    /// Its Parser AST.
    val: Val,
    /// The offense range.
    range: (usize, usize),
    /// `parent.respond_to?(:else?) && parent.else?`.
    parent_else: bool,
}

struct Walker<'a> {
    cfg: &'a Cfg,
    src: &'a [u8],
    eq: parser_eq::Options<'a>,
    /// parser_whitequark: `Set` sees stale hashes of `<<~` heredocs.
    stale: Option<ParserEq<'a>>,
    /// parser_whitequark on a binary source: a non-ASCII string value made
    /// with a `\u` escape is UTF-8, so not `eql?` to the same bytes made
    /// otherwise (ASCII-8BIT).
    u_escapes: bool,
    /// `current_offense_locations`.
    reported: HashSet<(usize, usize)>,
    offenses: Vec<Offense>,
}

fn range(n: &Node<'_>) -> (usize, usize) {
    let l = n.location();
    (l.start() as usize, l.end() as usize)
}

impl<'a> Walker<'a> {
    fn branch<'pr>(
        &self,
        stmts: Option<StatementsNode<'pr>>,
        range: (usize, usize),
        parent_else: bool,
    ) -> Option<Branch<'pr>> {
        let stmts = stmts.filter(|s| !s.body().is_empty())?;
        let node = stmts.as_node();
        Some(Branch {
            val: parser_eq::lower(&self.eq, &node),
            node,
            range,
            parent_else,
        })
    }

    /// An `else` clause's body, reported at its keyword.
    fn else_branch<'pr>(&self, e: &ElseNode<'pr>) -> Option<Branch<'pr>> {
        let k = e.else_keyword_loc();
        self.branch(e.statements(), (k.start() as usize, k.end() as usize), true)
    }

    fn on_branching_statement(&mut self, branches: Vec<Branch<'_>>) {
        let n = branches.len();
        let mut previous: Vec<&Branch<'_>> = vec![];
        for (i, b) in branches.iter().enumerate() {
            if !self.consider_branch(b, n, i) {
                continue;
            }
            // `Set#add?`.
            if !previous.iter().any(|p| self.set_eq(p, b)) {
                previous.push(b);
                continue;
            }
            if !self.reported.insert(b.range) {
                continue;
            }
            self.offenses.push(offense(
                COP_NAME,
                Severity::Warning,
                MSG.into(),
                b.range.0,
                b.range.1,
                None,
            ));
        }
    }

    /// `hash` and `eql?` of two branches.
    fn set_eq(&self, a: &Branch<'_>, b: &Branch<'_>) -> bool {
        if !strict_eq(&a.val, &b.val) {
            return false;
        }
        if self.u_escapes {
            let (ua, ub) = (utf8_strings(&a.node), utf8_strings(&b.node));
            if (ua.contains(&true) || ub.contains(&true)) && ua != ub {
                return false;
            }
        }
        let Some(st) = &self.stale else {
            return true;
        };
        if !self.has_squiggly(&a.node) && !self.has_squiggly(&b.node) {
            return true;
        }
        // The heredocs' cached hashes: their pre-dedent `str` children.
        let fresh = ParserEq {
            stale_heredoc_hash: false,
            ..*st
        };
        let (ha, hb) = (squiggly_heredocs(&a.node), squiggly_heredocs(&b.node));
        let stale = |v: &[Node<'_>]| v.iter().any(|h| st.sexp(h) != fresh.sexp(h));
        if !stale(&ha) && !stale(&hb) {
            return true;
        }
        ha.len() == hb.len() && ha.iter().zip(&hb).all(|(x, y)| st.sexp(x) == st.sexp(y))
    }

    fn has_squiggly(&self, n: &Node<'_>) -> bool {
        let (b, e) = range(n);
        self.src[b..e].windows(3).any(|w| w == b"<<~")
    }

    fn consider_branch(&self, b: &Branch<'_>, n: usize, i: usize) -> bool {
        if self.cfg.ignore_literal && self.literal_branch(&b.val) {
            return false;
        }
        if self.cfg.ignore_constant && b.val.ty() == Some("const") {
            return false;
        }
        !(self.cfg.ignore_duplicate_else && n > 2 && i == n - 1 && b.parent_else)
    }

    fn literal_branch(&self, v: &Val) -> bool {
        let Some(ty) = v.ty() else {
            return false;
        };
        if !is_literal(ty) || ty == "xstr" {
            return false;
        }
        if is_basic_literal(ty) {
            return true;
        }
        all_descendants(v, &|ty: &str| {
            is_basic_literal(ty) || ty == "pair" || (ty == "const" && self.cfg.ignore_constant)
        })
    }

    fn on_if(&mut self, node: &IfNode<'_>) {
        let mut branches = vec![];
        if node.if_keyword_loc().is_none() {
            // A ternary: `[if_branch, else_branch]`.
            branches.extend(self.branch(node.statements(), range(&node.as_node()), false));
            if let Some(e) = node.subsequent().and_then(|s| s.as_else_node())
                && let Some(s) = e.statements()
            {
                let r = range(&s.as_node());
                branches.extend(self.branch(Some(s), r, false));
            }
        } else {
            self.if_chain(node, range(&node.as_node()), &mut branches);
        }
        self.on_branching_statement(branches);
    }

    /// `[if_branch]`, then the flattened `elsif` chain and `else` body.
    fn if_chain<'pr>(&self, n: &IfNode<'pr>, range: (usize, usize), out: &mut Vec<Branch<'pr>>) {
        let subsequent = n.subsequent();
        out.extend(self.branch(n.statements(), range, subsequent.is_some()));
        let Some(s) = subsequent else {
            return;
        };
        if let Some(e) = s.as_if_node() {
            let r = (e.location().start() as usize, elsif_end(&e));
            self.if_chain(&e, r, out);
        } else if let Some(e) = s.as_else_node() {
            out.extend(self.else_branch(&e));
        }
    }

    fn on_unless(&mut self, node: &UnlessNode<'_>) {
        // Parser's `(if cond else_body body)`: `[if_branch, else_branch]`.
        let mut branches = vec![];
        let has_else = node.else_clause().is_some();
        if let Some(e) = node.else_clause() {
            let r = range(&node.as_node());
            branches.extend(self.branch(e.statements(), r, true));
        }
        let k = node.else_clause().map(|e| e.else_keyword_loc());
        let r = k.map_or(range(&node.as_node()), |k| {
            (k.start() as usize, k.end() as usize)
        });
        branches.extend(self.branch(node.statements(), r, has_else));
        self.on_branching_statement(branches);
    }

    /// A clause from its keyword to the end of its body.
    fn clause<'pr>(
        &self,
        keyword_start: u32,
        stmts: Option<StatementsNode<'pr>>,
    ) -> Option<Branch<'pr>> {
        let end = stmts.as_ref()?.location().end() as usize;
        self.branch(stmts, (keyword_start as usize, end), false)
    }

    fn on_case(&mut self, node: &CaseNode<'_>) {
        let mut branches = vec![];
        for w in &node.conditions() {
            if let Some(w) = w.as_when_node() {
                branches.extend(self.clause(w.location().start(), w.statements()));
            }
        }
        if let Some(e) = node.else_clause() {
            branches.extend(self.else_branch(&e));
        }
        self.on_branching_statement(branches);
    }

    fn on_case_match(&mut self, node: &CaseMatchNode<'_>) {
        let mut branches = vec![];
        for c in &node.conditions() {
            if let Some(c) = c.as_in_node() {
                branches.extend(self.clause(c.location().start(), c.statements()));
            }
        }
        if let Some(e) = node.else_clause() {
            branches.extend(self.else_branch(&e));
        }
        self.on_branching_statement(branches);
    }

    fn on_rescue(&mut self, node: &BeginNode<'_>) {
        let Some(first) = node.rescue_clause() else {
            return;
        };
        let mut branches = vec![];
        let mut cur = Some(first);
        while let Some(r) = cur.take() {
            branches.extend(self.clause(r.keyword_loc().start(), r.statements()));
            cur = r.subsequent();
        }
        if let Some(e) = node.else_clause() {
            branches.extend(self.else_branch(&e));
        }
        self.on_branching_statement(branches);
    }
}

/// The end of Parser's expression for an `elsif` node (`condition_map`
/// without an `end` token): its else body, else `else` keyword, body,
/// `then` keyword, condition.
fn elsif_end(n: &IfNode<'_>) -> usize {
    let stmts_end = |s: Option<StatementsNode<'_>>| {
        s.filter(|s| !s.body().is_empty())
            .map(|s| s.location().end() as usize)
    };
    match n.subsequent() {
        Some(s) => {
            if let Some(e) = s.as_if_node() {
                return elsif_end(&e);
            }
            let e = s.as_else_node().expect("an else clause");
            stmts_end(e.statements()).unwrap_or(e.else_keyword_loc().end() as usize)
        }
        None => stmts_end(n.statements())
            .or(n.then_keyword_loc().map(|t| t.end() as usize))
            .unwrap_or(n.predicate().location().end() as usize),
    }
}

impl<'pr> Visit<'pr> for Walker<'_> {
    fn visit_if_node(&mut self, node: &IfNode<'pr>) {
        // `elsif` nodes are checked with their outermost conditional.
        if !node
            .if_keyword_loc()
            .is_some_and(|k| k.as_slice() == b"elsif")
        {
            self.on_if(node);
        }
        ruby_prism::visit_if_node(self, node);
    }

    fn visit_unless_node(&mut self, node: &UnlessNode<'pr>) {
        self.on_unless(node);
        ruby_prism::visit_unless_node(self, node);
    }

    fn visit_case_node(&mut self, node: &CaseNode<'pr>) {
        self.on_case(node);
        ruby_prism::visit_case_node(self, node);
    }

    fn visit_case_match_node(&mut self, node: &CaseMatchNode<'pr>) {
        self.on_case_match(node);
        ruby_prism::visit_case_match_node(self, node);
    }

    fn visit_begin_node(&mut self, node: &BeginNode<'pr>) {
        self.on_rescue(node);
        ruby_prism::visit_begin_node(self, node);
    }

    // `forwarding`: a method's anonymous parameters, none in class bodies.
    fn visit_def_node(&mut self, node: &ruby_prism::DefNode<'pr>) {
        let outer = self.eq.forwarding;
        if let Some(r) = node.receiver() {
            self.visit(&r);
        }
        if let Some(p) = node.parameters() {
            self.visit(&p.as_node());
        }
        self.eq.forwarding = parser_eq::def_forwarding(node.parameters());
        if let Some(b) = node.body() {
            self.visit(&b);
        }
        self.eq.forwarding = outer;
    }

    fn visit_class_node(&mut self, node: &ruby_prism::ClassNode<'pr>) {
        self.visit(&node.constant_path());
        if let Some(s) = node.superclass() {
            self.visit(&s);
        }
        let outer = std::mem::take(&mut self.eq.forwarding);
        if let Some(b) = node.body() {
            self.visit(&b);
        }
        self.eq.forwarding = outer;
    }

    fn visit_module_node(&mut self, node: &ruby_prism::ModuleNode<'pr>) {
        let outer = std::mem::take(&mut self.eq.forwarding);
        ruby_prism::visit_module_node(self, node);
        self.eq.forwarding = outer;
    }

    fn visit_singleton_class_node(&mut self, node: &ruby_prism::SingletonClassNode<'pr>) {
        self.visit(&node.expression());
        let outer = std::mem::take(&mut self.eq.forwarding);
        if let Some(b) = node.body() {
            self.visit(&b);
        }
        self.eq.forwarding = outer;
    }
}

/// `eql?` on Parser ASTs: `==`, except that a `complex` literal's
/// imaginary part also compares by class (its `hash` differs).
fn strict_eq(a: &Val, b: &Val) -> bool {
    use parser_eq::Num;
    match (a, b) {
        (Val::Node(x), Val::Node(y)) => {
            x.ty == y.ty
                && x.children.len() == y.children.len()
                && x.children
                    .iter()
                    .zip(&y.children)
                    .all(|(p, q)| strict_eq(p, q))
        }
        (Val::Complex(x), Val::Complex(y)) => match (x, y) {
            (Num::Int(_), Num::Int(_))
            | (Num::Float(_), Num::Float(_))
            | (Num::Rational(..), Num::Rational(..)) => x == y,
            _ => false,
        },
        _ => a == b,
    }
}

/// Whether every node descendant of `v` (not `v`) has a type `f` accepts.
fn all_descendants(v: &Val, f: &dyn Fn(&str) -> bool) -> bool {
    let Val::Node(p) = v else {
        return true;
    };
    p.children.iter().all(|c| match c {
        Val::Node(n) => f(n.ty) && all_descendants(c, f),
        _ => true,
    })
}

/// For each string-like literal (or part) in `n`, in source order, whether
/// the Parser gem makes its value a non-ASCII UTF-8 string in a binary
/// source: it has a `\u` escape (Prism's forced UTF-8 flag). `__FILE__`
/// counts as one (never UTF-8-forced), so positions line up with the `str`s
/// of the lowering; [`Walker::set_eq`] compares the lists only when one of
/// them has a forced-UTF-8 value.
fn utf8_strings(n: &Node<'_>) -> Vec<bool> {
    struct U {
        out: Vec<bool>,
    }
    impl<'pr> Visit<'pr> for U {
        fn visit_string_node(&mut self, node: &ruby_prism::StringNode<'pr>) {
            let u = node.is_forced_utf8_encoding() && !node.unescaped().is_ascii();
            self.out.push(u);
        }
        fn visit_x_string_node(&mut self, node: &ruby_prism::XStringNode<'pr>) {
            let u = node.is_forced_utf8_encoding() && !node.unescaped().is_ascii();
            self.out.push(u);
        }
        // `__FILE__` is a `str` too (never forced UTF-8).
        fn visit_source_file_node(&mut self, _: &ruby_prism::SourceFileNode<'pr>) {
            self.out.push(false);
        }
        fn visit_symbol_node(&mut self, node: &ruby_prism::SymbolNode<'pr>) {
            let u = node.is_forced_utf8_encoding() && !node.unescaped().is_ascii();
            self.out.push(u);
        }
    }
    let mut u = U { out: vec![] };
    u.visit(n);
    u.out
}

/// The `<<~` heredocs in `n`, in source order.
fn squiggly_heredocs<'pr>(n: &Node<'pr>) -> Vec<Node<'pr>> {
    struct H<'pr> {
        out: Vec<Node<'pr>>,
    }
    impl<'pr> Visit<'pr> for H<'pr> {
        fn visit_string_node(&mut self, node: &ruby_prism::StringNode<'pr>) {
            if node
                .opening_loc()
                .is_some_and(|l| l.as_slice().starts_with(b"<<~"))
            {
                self.out.push(node.as_node());
            }
        }
        fn visit_interpolated_string_node(
            &mut self,
            node: &ruby_prism::InterpolatedStringNode<'pr>,
        ) {
            if node
                .opening_loc()
                .is_some_and(|l| l.as_slice().starts_with(b"<<~"))
            {
                self.out.push(node.as_node());
            }
            ruby_prism::visit_interpolated_string_node(self, node);
        }
    }
    let mut h = H { out: vec![] };
    h.visit(n);
    h.out
}

/// rubocop-ast's `LITERALS`.
fn is_literal(ty: &str) -> bool {
    is_basic_literal(ty)
        || matches!(
            ty,
            "dstr" | "xstr" | "dsym" | "array" | "hash" | "irange" | "erange" | "regexp"
        )
}

/// rubocop-ast's `BASIC_LITERALS`.
fn is_basic_literal(ty: &str) -> bool {
    matches!(
        ty,
        "str"
            | "int"
            | "float"
            | "sym"
            | "true"
            | "false"
            | "nil"
            | "complex"
            | "rational"
            | "regopt"
    )
}
