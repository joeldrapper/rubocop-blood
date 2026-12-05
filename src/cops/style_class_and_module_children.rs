//! `Style/ClassAndModuleChildren`, matched on Prism's AST.
//!
//! Parser's `node.parent` of a `class`/`module` is reconstructed from
//! Prism's ancestors: a definition that is the only statement of a body has
//! that body's owner as its parent (a `class`/`module` when the body is a
//! plain `StatementsNode` of one), while one of several statements has a
//! `begin`. `heuristic_namespace_keyword`'s `left_sibling` is the previous
//! Parser child of that parent, rebuilt for the parents a definition is
//! found in (statement lists, `if`/`unless`/`while`/`case`/`when`, `else`,
//! `ensure`, call arguments).
//!
//! The project index (`AllCops: UseProjectIndex`) is left to the bridge.

use super::util::alignment_corrector::{self, Indentation, StringRanges};
use super::util::{begins_its_line, column, line0, offense};
use crate::offense::{Edit, Offense, Severity};
use crate::source::SourceFile;
use ruby_prism::{Location, Node, Visit};
use std::cell::OnceCell;

pub const COP_NAME: &str = "Style/ClassAndModuleChildren";

const NESTED_MSG: &str = "Use nested module/class definitions instead of compact style.";
const COMPACT_MSG: &str = "Use compact module/class definition instead of nested style.";

/// This cop's entry ([`super::Cop`]).
pub const COP: super::Cop = super::Cop {
    status: super::Status::Ported,
    native: Some(&ClassAndModuleChildren),
    notes: "zero diffs: spec corpus (50), real-world corpus own and default config (3582), \
            EnforcedStyle compact, EnforcedStyleForClasses compact, EnforcedStyleForModules \
            compact (alone and with EnforcedStyle compact). Not yet run: the \
            EnforcedStyle compact + EnforcedStyleForModules nested and both-nested variants, \
            the -a/-A difftest runs, cargo test and clippy. `UseProjectIndex` goes to the bridge",
};

pub struct ClassAndModuleChildren;

#[derive(Clone, Copy, PartialEq, Eq, Debug)]
enum Style {
    Nested,
    Compact,
}

struct Settings {
    classes: Style,
    modules: Style,
    /// `configured_indentation_width` (the cop's `IndentationWidth`, then
    /// `Layout/IndentationWidth: Width`, then 2).
    width: i64,
    /// What `AlignmentCorrector` uses.
    indentation: Indentation,
}

impl super::NativeCop for ClassAndModuleChildren {
    fn name(&self) -> &'static str {
        COP_NAME
    }

    fn configure(
        &self,
        cop_config: &crate::config::CopConfig,
        config: &crate::config::Config,
    ) -> Result<Box<dyn super::ConfiguredCop>, String> {
        use crate::config::Value;
        if !matches!(
            config.all_cops("UseProjectIndex"),
            None | Some(Value::Nil) | Some(Value::Bool(false))
        ) {
            return Err("UseProjectIndex".into());
        }
        let style = match cop_config.str("EnforcedStyle") {
            Some("nested") => Style::Nested,
            Some("compact") => Style::Compact,
            other => return Err(format!("EnforcedStyle {other:?}")),
        };
        let kind_style = |key: &str| -> Result<Style, String> {
            match cop_config.get(key) {
                None | Some(Value::Nil) => Ok(style),
                Some(Value::Str(s)) | Some(Value::Sym(s)) if s == "nested" => Ok(Style::Nested),
                Some(Value::Str(s)) | Some(Value::Sym(s)) if s == "compact" => Ok(Style::Compact),
                Some(v) => Err(format!("{key} {v:?}")),
            }
        };
        let classes = kind_style("EnforcedStyleForClasses")?;
        let modules = kind_style("EnforcedStyleForModules")?;
        let layout_width = match config
            .for_cop("Layout/IndentationWidth")
            .and_then(|c| c.get("Width"))
        {
            None | Some(Value::Nil) | Some(Value::Bool(false)) => 2,
            Some(Value::Int(i)) => *i,
            Some(v) => return Err(format!("Layout/IndentationWidth Width {v:?}")),
        };
        let width = match cop_config.get("IndentationWidth") {
            None | Some(Value::Nil) | Some(Value::Bool(false)) => layout_width,
            Some(Value::Int(i)) => *i,
            Some(v) => return Err(format!("IndentationWidth {v:?}")),
        };
        if width < 0 || layout_width < 0 {
            return Err("negative IndentationWidth".into());
        }
        let using_tabs = config
            .for_cop("Layout/IndentationStyle")
            .and_then(|c| c.str("EnforcedStyle"))
            == Some("tabs");
        Ok(Box::new(Settings {
            classes,
            modules,
            width,
            indentation: Indentation {
                using_tabs,
                width: layout_width,
            },
        }))
    }

    fn native_autocorrect(&self) -> bool {
        true
    }
}

impl super::ConfiguredCop for Settings {
    fn investigate(&self, file: &super::FileContext<'_>) -> Vec<Offense> {
        let mut v = Checker {
            file,
            src: &file.source.raw,
            settings: self,
            stack: vec![],
            ignored: vec![],
            offenses: vec![],
            strings: OnceCell::new(),
            comments: OnceCell::new(),
        };
        v.visit(&file.parse.node());
        v.offenses
    }
}

/// A Parser `class` or `module`.
enum Def<'pr> {
    Class(ruby_prism::ClassNode<'pr>),
    Module(ruby_prism::ModuleNode<'pr>),
}

impl<'pr> Def<'pr> {
    fn from(node: &Node<'pr>) -> Option<Def<'pr>> {
        if let Some(c) = node.as_class_node() {
            Some(Def::Class(c))
        } else {
            node.as_module_node().map(Def::Module)
        }
    }

    fn dup(&self) -> Def<'pr> {
        match self {
            Def::Class(c) => Def::Class(c.as_node().as_class_node().unwrap()),
            Def::Module(m) => Def::Module(m.as_node().as_module_node().unwrap()),
        }
    }

    fn is_class(&self) -> bool {
        matches!(self, Def::Class(_))
    }

    fn type_name(&self) -> &'static str {
        if self.is_class() { "class" } else { "module" }
    }

    fn location(&self) -> Location<'pr> {
        match self {
            Def::Class(c) => c.location(),
            Def::Module(m) => m.location(),
        }
    }

    fn keyword(&self) -> Location<'pr> {
        match self {
            Def::Class(c) => c.class_keyword_loc(),
            Def::Module(m) => m.module_keyword_loc(),
        }
    }

    fn identifier(&self) -> Node<'pr> {
        match self {
            Def::Class(c) => c.constant_path(),
            Def::Module(m) => m.constant_path(),
        }
    }

    fn superclass(&self) -> Option<Node<'pr>> {
        match self {
            Def::Class(c) => c.superclass(),
            Def::Module(_) => None,
        }
    }

    fn body(&self) -> Option<Node<'pr>> {
        match self {
            Def::Class(c) => c.body(),
            Def::Module(m) => m.body(),
        }
    }

    fn end_keyword(&self) -> Location<'pr> {
        match self {
            Def::Class(c) => c.end_keyword_loc(),
            Def::Module(m) => m.end_keyword_loc(),
        }
    }

    /// The Parser body when it is a lone `class`/`module`
    /// (`needs_compacting?`).
    fn compactable_body(&self) -> Option<Def<'pr>> {
        let body = self.body()?.as_statements_node()?;
        let stmts = body.body();
        if stmts.len() != 1 {
            return None;
        }
        Def::from(&stmts.iter().next()?)
    }
}

fn range(loc: &Location<'_>) -> (usize, usize) {
    (loc.start() as usize, loc.end() as usize)
}

fn same(a: &Node<'_>, b: &Node<'_>) -> bool {
    range(&a.location()) == range(&b.location())
}

/// The namespace of a constant identifier: `None` for a bare constant,
/// `Some(None)` for a `cbase` (`::Foo`), `Some(Some(node))` otherwise.
fn namespace<'pr>(ident: &Node<'pr>) -> Option<Option<Node<'pr>>> {
    ident.as_constant_path_node().map(|p| p.parent())
}

/// `const_namespace?`: every scope of the namespace is a constant (or
/// `cbase`).
fn const_namespace(node: Option<&Node<'_>>) -> bool {
    let Some(node) = node else { return true };
    if node.as_constant_read_node().is_some() {
        return true;
    }
    match node.as_constant_path_node() {
        Some(p) => const_namespace(p.parent().as_ref()),
        None => false,
    }
}

/// Parser's structural `==` on two constant nodes (`false` when either is
/// not a constant chain).
fn const_eq(a: &Node<'_>, b: &Node<'_>) -> bool {
    if let (Some(x), Some(y)) = (a.as_constant_read_node(), b.as_constant_read_node()) {
        return x.name().as_slice() == y.name().as_slice();
    }
    let (Some(x), Some(y)) = (a.as_constant_path_node(), b.as_constant_path_node()) else {
        return false;
    };
    let (Some(xn), Some(yn)) = (x.name(), y.name()) else {
        return false;
    };
    if xn.as_slice() != yn.as_slice() {
        return false;
    }
    match (x.parent(), y.parent()) {
        (None, None) => true,
        (Some(p), Some(q)) => const_eq(&p, &q),
        _ => false,
    }
}

/// `const_name`: `nil` (an empty interpolation) for a non-constant. The
/// names are Parser's buffer bytes (Prism's names keep the source
/// encoding's raw bytes).
fn const_name(src: &SourceFile, node: &Node<'_>, out: &mut Vec<u8>) {
    if let Some(c) = node.as_constant_read_node() {
        let (b, e) = range(&c.location());
        src.buffer_bytes(b, e, out);
    } else if let Some(p) = node.as_constant_path_node() {
        if let Some(parent) = p.parent() {
            const_name(src, &parent, out);
            out.extend_from_slice(b"::");
        }
        if p.name().is_some() {
            let (b, e) = range(&p.name_loc());
            src.buffer_bytes(b, e, out);
        }
    }
}

/// Finds a `class` whose identifier equals `target` (`each_node(:class)`).
struct ClassFinder<'a, 'pr> {
    target: &'a Node<'pr>,
    found: bool,
}

impl<'pr> Visit<'pr> for ClassFinder<'_, 'pr> {
    fn visit_class_node(&mut self, node: &ruby_prism::ClassNode<'pr>) {
        if self.found {
            return;
        }
        if const_eq(&node.constant_path(), self.target) {
            self.found = true;
            return;
        }
        ruby_prism::visit_class_node(self, node);
    }
}

struct Checker<'a, 'pr> {
    file: &'a super::FileContext<'pr>,
    src: &'a [u8],
    settings: &'a Settings,
    /// Prism ancestors, the current node last.
    stack: Vec<Node<'pr>>,
    /// Starts of the nodes `ignore_node` was called on.
    ignored: Vec<usize>,
    offenses: Vec<Offense>,
    strings: OnceCell<StringRanges>,
    /// `(begin, end, 0-based line, associable)` of every comment.
    comments: OnceCell<Vec<(usize, usize, usize, bool)>>,
}

impl<'pr> Visit<'pr> for Checker<'_, 'pr> {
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

    // Children Prism types concretely are visited without
    // `visit_branch_node_enter`; these put them on the stack.
    fn visit_statements_node(&mut self, node: &ruby_prism::StatementsNode<'pr>) {
        let pushed = self.push_concrete(node.as_node(), |n| n.as_statements_node().is_some());
        ruby_prism::visit_statements_node(self, node);
        self.pop_concrete(pushed);
    }

    fn visit_else_node(&mut self, node: &ruby_prism::ElseNode<'pr>) {
        let pushed = self.push_concrete(node.as_node(), |n| n.as_else_node().is_some());
        ruby_prism::visit_else_node(self, node);
        self.pop_concrete(pushed);
    }

    fn visit_ensure_node(&mut self, node: &ruby_prism::EnsureNode<'pr>) {
        let pushed = self.push_concrete(node.as_node(), |n| n.as_ensure_node().is_some());
        ruby_prism::visit_ensure_node(self, node);
        self.pop_concrete(pushed);
    }

    fn visit_rescue_node(&mut self, node: &ruby_prism::RescueNode<'pr>) {
        let pushed = self.push_concrete(node.as_node(), |n| n.as_rescue_node().is_some());
        ruby_prism::visit_rescue_node(self, node);
        self.pop_concrete(pushed);
    }

    fn visit_when_node(&mut self, node: &ruby_prism::WhenNode<'pr>) {
        let pushed = self.push_concrete(node.as_node(), |n| n.as_when_node().is_some());
        ruby_prism::visit_when_node(self, node);
        self.pop_concrete(pushed);
    }

    fn visit_class_node(&mut self, node: &ruby_prism::ClassNode<'pr>) {
        let def = Def::Class(node.as_node().as_class_node().unwrap());
        // `return if node.parent_class && style_for_classes != :nested`
        if !(node.superclass().is_some() && self.settings.classes != Style::Nested) {
            self.check_style(def, self.settings.classes);
        }
        ruby_prism::visit_class_node(self, node);
    }

    fn visit_module_node(&mut self, node: &ruby_prism::ModuleNode<'pr>) {
        self.check_style(
            Def::Module(node.as_node().as_module_node().unwrap()),
            self.settings.modules,
        );
        ruby_prism::visit_module_node(self, node);
    }
}

impl<'a, 'pr> Checker<'a, 'pr> {
    /// Pushes `node` unless `visit_branch_node_enter` already did.
    fn push_concrete(&mut self, node: Node<'pr>, kind: impl Fn(&Node<'pr>) -> bool) -> bool {
        let r = range(&node.location());
        if self
            .stack
            .last()
            .is_some_and(|top| kind(top) && range(&top.location()) == r)
        {
            return false;
        }
        self.stack.push(node);
        true
    }

    fn pop_concrete(&mut self, pushed: bool) {
        if pushed {
            self.stack.pop();
        }
    }

    fn style_for(&self, class: bool) -> Style {
        if class {
            self.settings.classes
        } else {
            self.settings.modules
        }
    }

    /// The Prism ancestor `n` levels above the current node (1 = parent).
    fn ancestor(&self, n: usize) -> Option<&Node<'pr>> {
        self.stack.len().checked_sub(n + 1).map(|i| &self.stack[i])
    }

    /// `node.parent&.type?(:class, :module)`.
    fn parent_is_def(&self) -> bool {
        let Some(p) = self.ancestor(1).and_then(|p| p.as_statements_node()) else {
            return false;
        };
        p.body().len() == 1
            && self
                .ancestor(2)
                .is_some_and(|gp| gp.as_class_node().is_some() || gp.as_module_node().is_some())
    }

    fn check_style(&mut self, def: Def<'pr>, style: Style) {
        let ident = def.identifier();
        if ident.as_constant_read_node().is_none() && ident.as_constant_path_node().is_none() {
            return;
        }
        let ns = namespace(&ident);
        // `return if node.identifier.namespace&.cbase_type?`
        if let Some(None) = ns {
            return;
        }
        if !const_namespace(ns.flatten().as_ref()) {
            return;
        }
        if style == Style::Nested {
            // compact_node_name?
            if ident.as_constant_path_node().is_none() || self.parent_is_def() {
                return;
            }
            let d = def.dup();
            self.add(&def, NESTED_MSG, |c| c.nest_definition(d));
        } else {
            if self.parent_is_def() || def.compactable_body().is_none() {
                return;
            }
            let d = def.dup();
            self.add(&def, COMPACT_MSG, |c| c.compact_definition(d));
        }
    }

    fn add(&mut self, def: &Def<'pr>, message: &str, correct: impl FnOnce(&mut Self) -> Vec<Edit>) {
        let (begin, end) = range(&def.identifier().location());
        // The corrector block (with its `ignore_node`) runs only when no
        // directive disables a line of the offense (`enabled_lines?`).
        let mut edits = if self.file.enabled_lines(COP_NAME, begin, end) {
            correct(self)
        } else {
            vec![]
        };
        edits.sort_by_key(|e| (e.begin, e.end));
        self.offenses.push(offense(
            COP_NAME,
            Severity::Convention,
            message.to_string(),
            begin,
            end,
            if edits.is_empty() { None } else { Some(edits) },
        ));
    }

    // ---- nested ------------------------------------------------------

    fn nest_definition(&self, def: Def<'pr>) -> Vec<Edit> {
        let class_keyword = self.namespace_is_class(&def);
        if self.style_for(class_keyword) == Style::Compact {
            return vec![];
        }
        let src = self.file.source;
        let keyword = def.keyword();
        let leading = self.leading_spaces(keyword.start() as usize);
        let mut padding = " ".repeat(column(src, keyword.start() as usize));
        padding.push_str(&" ".repeat(self.settings.width as usize));
        padding.push_str(&leading);
        let end = def.end_keyword();
        let end_col = " ".repeat(column(src, end.start() as usize));
        let trailing_padding = padding.replacen(&end_col, "", 1);
        let ident = def.identifier();
        let colons = ident.as_constant_path_node().unwrap().delimiter_loc();
        let original = &self.src[range(&keyword).0..range(&keyword).1];
        let mut split = format!("\n{padding}").into_bytes();
        split.extend_from_slice(original);
        split.push(b' ');
        vec![
            edit(
                range(&keyword),
                if class_keyword { "class" } else { "module" }.into(),
            ),
            edit(range(&colons), split),
            edit(
                range(&end),
                format!("{trailing_padding}end\n{leading}end").into_bytes(),
            ),
        ]
    }

    /// `heuristic_namespace_keyword(node) == 'class'`.
    fn namespace_is_class(&self, def: &Def<'pr>) -> bool {
        let ident = def.identifier();
        let Some(Some(ns)) = namespace(&ident) else {
            return false;
        };
        let mut finder = ClassFinder {
            target: &ns,
            found: false,
        };
        for node in self.left_sibling() {
            finder.visit(&node);
            if finder.found {
                return true;
            }
        }
        false
    }

    /// The nodes making up Parser's `node.left_sibling` (empty when it is
    /// missing or not a node).
    fn left_sibling(&self) -> Vec<Node<'pr>> {
        let Some(me) = self.ancestor(0) else {
            return vec![];
        };
        let Some(parent) = self.ancestor(1) else {
            return vec![];
        };
        if let Some(args) = parent.as_arguments_node() {
            let list: Vec<Node<'pr>> = args.arguments().iter().collect();
            return match list.iter().position(|n| same(n, me)) {
                Some(i) if i > 0 => list.into_iter().nth(i - 1).into_iter().collect(),
                _ => vec![],
            };
        }
        let Some(stmts) = parent.as_statements_node() else {
            return vec![];
        };
        let list: Vec<Node<'pr>> = stmts.body().iter().collect();
        if list.len() > 1 {
            return match list.iter().position(|n| same(n, me)) {
                Some(i) if i > 0 => list.into_iter().nth(i - 1).into_iter().collect(),
                _ => vec![],
            };
        }
        let Some(gp) = self.ancestor(2) else {
            return vec![];
        };
        let all = |s: Option<ruby_prism::StatementsNode<'pr>>| -> Vec<Node<'pr>> {
            s.map(|s| s.body().iter().collect()).unwrap_or_default()
        };
        let is_stmts = |s: Option<ruby_prism::StatementsNode<'pr>>| {
            s.is_some_and(|s| range(&s.location()) == range(&stmts.location()))
        };
        if let Some(n) = gp.as_if_node() {
            return if is_stmts(n.statements()) {
                vec![n.predicate()]
            } else {
                vec![]
            };
        }
        if let Some(n) = gp.as_unless_node() {
            // `(if cond else_body body)`
            return if is_stmts(n.statements()) {
                all(n.else_clause().and_then(|e| e.statements()))
            } else {
                vec![]
            };
        }
        if let Some(n) = gp.as_while_node() {
            return vec![n.predicate()];
        }
        if let Some(n) = gp.as_until_node() {
            return vec![n.predicate()];
        }
        if let Some(n) = gp.as_when_node() {
            return n.conditions().iter().last().into_iter().collect();
        }
        if let Some(n) = gp.as_for_node() {
            return vec![n.collection()];
        }
        if let Some(n) = gp.as_singleton_class_node() {
            return vec![n.expression()];
        }
        if let Some(n) = gp.as_rescue_node() {
            return n.reference().into_iter().collect();
        }
        if let Some(n) = gp.as_block_node() {
            return n.parameters().into_iter().collect();
        }
        if let Some(n) = gp.as_lambda_node() {
            return n.parameters().into_iter().collect();
        }
        if let Some(n) = gp.as_def_node() {
            return n.parameters().map(|p| p.as_node()).into_iter().collect();
        }
        if gp.as_else_node().is_some() {
            let Some(ggp) = self.ancestor(3) else {
                return vec![];
            };
            if let Some(n) = ggp.as_if_node() {
                return all(n.statements());
            }
            if let Some(n) = ggp.as_unless_node() {
                return vec![n.predicate()];
            }
            if let Some(n) = ggp.as_case_node() {
                return n.conditions().iter().last().into_iter().collect();
            }
            if let Some(n) = ggp.as_case_match_node() {
                return n.conditions().iter().last().into_iter().collect();
            }
            if let Some(n) = ggp.as_begin_node() {
                let mut last = n.rescue_clause();
                while let Some(r) = last.as_ref().and_then(|r| r.subsequent()) {
                    last = Some(r);
                }
                return match last {
                    Some(r) => vec![r.as_node()],
                    None => all(n.statements()),
                };
            }
            return vec![];
        }
        if gp.as_ensure_node().is_some()
            && let Some(n) = self.ancestor(3).and_then(|n| n.as_begin_node())
        {
            let mut v = all(n.statements());
            v.extend(n.rescue_clause().map(|r| r.as_node()));
            v.extend(n.else_clause().map(|e| e.as_node()));
            return v;
        }
        vec![]
    }

    /// `node.source_range.source_line[/\A\s*/]` for a node starting at `byte`.
    fn leading_spaces(&self, byte: usize) -> String {
        let text = self.file.source.line_text(line0(self.file.source, byte));
        text.chars()
            .take_while(|c| matches!(c, ' ' | '\t' | '\n' | '\x0b' | '\x0c' | '\r'))
            .collect()
    }

    /// `spaces_size(leading_spaces(node))`.
    fn indentation_size(&self, byte: usize) -> i64 {
        self.leading_spaces(byte)
            .chars()
            .map(|c| if c == '\t' { self.settings.width } else { 1 })
            .sum()
    }

    // ---- compact -----------------------------------------------------

    fn compact_definition(&mut self, def: Def<'pr>) -> Vec<Edit> {
        let inner = def.compactable_body().unwrap();
        if self.style_for(inner.is_class()) == Style::Nested {
            return vec![];
        }
        let ancestors_ignored = self.stack[..self.stack.len() - 1].iter().any(|n| {
            Def::from(n).is_some() && self.ignored.contains(&(n.location().start() as usize))
        });
        if ancestors_ignored {
            return vec![];
        }
        self.ignored.push(def.location().start() as usize);
        let mut edits = vec![];
        // compact_node
        let mut replacement = Vec::new();
        for text in self.body_comments(&def, &inner) {
            replacement.extend_from_slice(&text);
            replacement.push(b'\n');
        }
        replacement.extend_from_slice(inner.type_name().as_bytes());
        replacement.push(b' ');
        const_name(self.file.source, &def.identifier(), &mut replacement);
        replacement.extend_from_slice(b"::");
        const_name(self.file.source, &inner.identifier(), &mut replacement);
        edits.push(edit(
            (
                def.keyword().start() as usize,
                inner.identifier().location().end() as usize,
            ),
            replacement,
        ));
        edits.push(self.remove_end(&inner));
        edits.extend(self.unindent(&def, &inner));
        edits
    }

    /// `remove_end(corrector, body)`.
    fn remove_end(&self, inner: &Def<'pr>) -> Edit {
        let src = self.file.source;
        let (eb, ee) = range(&inner.end_keyword());
        if begins_its_line(src, eb) {
            // `end_keyword.begin_pos - end_keyword.column` through one
            // character past `end`.
            let start = super::util::line_start_of(src, eb);
            let stop = match self.src.get(ee) {
                Some(b'\r') if self.src.get(ee + 1) == Some(&b'\n') => ee + 2,
                Some(&b) => ee + utf8_len(b),
                None => ee + 1,
            };
            return edit((start, stop.min(self.src.len())), vec![]);
        }
        // `inline_end_range`: indexes `processed_source.raw_source` (CRLF
        // kept) with a buffer position (CRLF as LF), as upstream does.
        let begin = if self.src.windows(2).any(|w| w == b"\r\n") {
            let starts = raw_char_starts(src, self.src);
            let mut pos = src.line_index().char_offset(eb);
            // An ASCII byte is always a character of its own.
            let at = |p: usize| {
                p.checked_sub(1)
                    .and_then(|i| starts.get(i))
                    .map(|&b| self.src[b])
            };
            while at(pos) == Some(b' ') {
                pos -= 1;
            }
            if at(pos) == Some(b';') {
                pos -= 1;
            }
            super::util::byte_at_char(src, pos)
        } else {
            let mut pos = eb;
            while pos > 0 && self.src[pos - 1] == b' ' {
                pos -= 1;
            }
            if pos > 0 && self.src[pos - 1] == b';' {
                pos -= 1;
            }
            pos
        };
        edit((begin, ee), vec![])
    }

    /// `unindent(corrector, node)`.
    fn unindent(&self, def: &Def<'pr>, inner: &Def<'pr>) -> Vec<Edit> {
        // `node.body.children.last`: the inner definition's body slot.
        let Some(body) = inner.body() else {
            return vec![];
        };
        let Some(body_start) = parser_body_start(&body) else {
            return vec![];
        };
        let delta = self.indentation_size(def.location().start() as usize) + self.settings.width
            - self.indentation_size(body_start);
        if delta >= 0 {
            return vec![];
        }
        let src = self.file.source;
        let first_line = line0(src, inner.identifier().location().start() as usize) + 1;
        let end_line = line0(src, inner.end_keyword().start() as usize);
        if end_line == 0 || first_line > end_line - 1 {
            return vec![];
        }
        let idx = src.line_index();
        let begin = idx.line_start(first_line);
        let end = super::util::line_end_of(self.src, idx.line_start(end_line - 1));
        let strings = self
            .strings
            .get_or_init(|| StringRanges::new(self.src, self.file.parse));
        alignment_corrector::correct_range(
            self.src,
            strings,
            begin,
            end,
            delta,
            true,
            self.settings.indentation,
        )
    }

    /// The texts of `processed_source.ast_with_comments[node.body]`:
    /// Parser's associator gives the inner definition the comments between
    /// the outer identifier's line and it, and those inside it after its
    /// last child (or on its `end` line).
    fn body_comments(&self, def: &Def<'pr>, inner: &Def<'pr>) -> Vec<Vec<u8>> {
        let src = self.file.source;
        let comments = self.comments.get_or_init(|| self.collect_comments());
        let ident_end = def.identifier().location().end() as usize;
        let ident_line = line0(src, ident_end);
        let (ib, ie) = range(&inner.location());
        let inner_last_line = line0(src, ie);
        let last_child_end = match (inner.body(), inner.superclass()) {
            (Some(b), _) => parser_body_end(&b),
            (None, Some(s)) => s.location().end() as usize,
            (None, None) => inner.identifier().location().end() as usize,
        };
        let last_child_line = line0(src, last_child_end);
        comments
            .iter()
            .filter(|&&(b, e, line, ok)| {
                ok && b >= ident_end
                    && line != ident_line
                    && (e <= ib
                        || (b >= last_child_end
                            && line != last_child_line
                            && (e <= ie || line == inner_last_line)))
            })
            .map(|&(b, e, _, _)| {
                // `Comment#text`: Parser's buffer bytes (transcoded, CRLF
                // as LF), never a lossy UTF-8 decoding.
                let mut text = Vec::new();
                src.buffer_bytes(b, e, &mut text);
                while text.last() == Some(&b'\r') {
                    text.pop();
                }
                text
            })
            .collect()
    }

    fn collect_comments(&self) -> Vec<(usize, usize, usize, bool)> {
        let src = self.file.source;
        let mut v: Vec<(usize, usize, usize, bool)> = self
            .file
            .parse
            .comments()
            .map(|c| {
                let (b, e) = range(&c.location());
                (b, e, line0(src, b), true)
            })
            .collect();
        // `advance_through_directives`: a leading shebang, magic comment
        // and encoding comment are never associated.
        let mut i = 0;
        let src_bytes = self.src;
        let text = |v: &[(usize, usize, usize, bool)], i: usize| -> Vec<u8> {
            src_bytes[v[i].0..v[i].1].to_vec()
        };
        if i < v.len() && text(&v, i).starts_with(b"#!") {
            v[i].3 = false;
            i += 1;
        }
        if i < v.len() && magic_comment(&text(&v, i)) {
            v[i].3 = false;
            i += 1;
        }
        if i < v.len() && encoding_comment(&text(&v, i)) {
            v[i].3 = false;
        }
        v
    }
}

fn edit((begin, end): (usize, usize), replacement: Vec<u8>) -> Edit {
    Edit {
        begin,
        end,
        replacement,
        replacement_json: None,
    }
}

/// Where each character of `processed_source.raw_source` starts. Parser's
/// `Buffer.reencode_string` force-encodes that very string to the
/// magic-comment encoding, so its characters are the source encoding's
/// (one per byte for binary and single-byte encodings), CRs included. For
/// UTF-8, Ruby counts each byte of an invalid sequence as a character of
/// its own (a lossy decoding would merge an incomplete one into one
/// U+FFFD).
fn raw_char_starts(src: &SourceFile, bytes: &[u8]) -> Vec<usize> {
    let mut starts = Vec::with_capacity(bytes.len());
    let mut i = 0;
    if src.encoding().name == "UTF-8" {
        for chunk in bytes.utf8_chunks() {
            starts.extend(chunk.valid().char_indices().map(|(j, _)| i + j));
            i += chunk.valid().len();
            starts.extend(i..i + chunk.invalid().len());
            i += chunk.invalid().len();
        }
    } else {
        while i < bytes.len() {
            starts.push(i);
            i += src.char_len_at(bytes, i);
        }
    }
    starts
}

fn utf8_len(b: u8) -> usize {
    match b {
        0xf0..=0xff => 4,
        0xe0..=0xef => 3,
        0xc0..=0xdf => 2,
        _ => 1,
    }
}

/// `/^#\s*(-\*-|)\s*(frozen_string_literal|warn_indent|warn_past_scope):.*\1$/`
fn magic_comment(text: &[u8]) -> bool {
    let s = String::from_utf8_lossy(text);
    let Some(rest) = s.strip_prefix('#') else {
        return false;
    };
    let rest = rest.trim_start();
    let (emacs, rest) = match rest.strip_prefix("-*-") {
        Some(r) => (true, r.trim_start()),
        None => (false, rest),
    };
    let named = ["frozen_string_literal:", "warn_indent:", "warn_past_scope:"]
        .iter()
        .any(|k| rest.starts_with(k));
    named && (!emacs || rest.trim_end_matches('\r').ends_with("-*-"))
}

/// `Buffer::ENCODING_RE`: `/[\s#](en)?coding\s*[:=]\s*([A-Za-z0-9_-]+)/`.
fn encoding_comment(text: &[u8]) -> bool {
    let n = text.len();
    for i in 0..n {
        if !(text[i] == b'#' || super::util::is_space(text[i])) {
            continue;
        }
        let mut j = i + 1;
        if text[j.min(n)..].starts_with(b"en") {
            j += 2;
        }
        if !text[j.min(n)..].starts_with(b"coding") {
            continue;
        }
        j += 6;
        while j < n && super::util::is_space(text[j]) {
            j += 1;
        }
        if j >= n || !(text[j] == b':' || text[j] == b'=') {
            continue;
        }
        j += 1;
        while j < n && super::util::is_space(text[j]) {
            j += 1;
        }
        if j < n && (text[j].is_ascii_alphanumeric() || text[j] == b'_' || text[j] == b'-') {
            return true;
        }
    }
    false
}

/// Where Parser's node for a class/module body slot starts.
fn parser_body_start(body: &Node<'_>) -> Option<usize> {
    if let Some(s) = body.as_statements_node() {
        return Some(s.location().start() as usize);
    }
    let b = body.as_begin_node()?;
    if let Some(s) = b.statements().filter(|s| !s.body().is_empty()) {
        return Some(s.location().start() as usize);
    }
    if let Some(r) = b.rescue_clause() {
        return Some(r.location().start() as usize);
    }
    if let Some(e) = b.else_clause() {
        return Some(e.location().start() as usize);
    }
    b.ensure_clause().map(|e| e.location().start() as usize)
}

/// Where Parser's node for a class/module body slot ends.
fn parser_body_end(body: &Node<'_>) -> usize {
    if let Some(s) = body.as_statements_node() {
        return s.location().end() as usize;
    }
    let Some(b) = body.as_begin_node() else {
        return body.location().end() as usize;
    };
    let stmts_end = |s: Option<ruby_prism::StatementsNode<'_>>, kw: Location<'_>| {
        s.map_or(kw.end() as usize, |s| s.location().end() as usize)
    };
    if let Some(e) = b.ensure_clause() {
        return stmts_end(e.statements(), e.ensure_keyword_loc());
    }
    if let Some(e) = b.else_clause() {
        return stmts_end(e.statements(), e.else_keyword_loc());
    }
    if let Some(mut r) = b.rescue_clause() {
        while let Some(n) = r.subsequent() {
            r = n;
        }
        if let Some(s) = r.statements() {
            return s.location().end() as usize;
        }
        if let Some(reference) = r.reference() {
            return reference.location().end() as usize;
        }
        if let Some(last) = r.exceptions().iter().last() {
            return last.location().end() as usize;
        }
        return r.keyword_loc().end() as usize;
    }
    b.statements()
        .map_or(b.location().end() as usize, |s| s.location().end() as usize)
}
