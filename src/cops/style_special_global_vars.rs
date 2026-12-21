//! `Style/SpecialGlobalVars`, matched on Prism's AST.
//!
//! Upstream's `on_gvar` sees every Parser `gvar`, which in Prism is a
//! `GlobalVariableReadNode` (`$1` and `$&` are other node types in both),
//! except the names of `alias $a $b`.
//!
//! The correction climbs from the `gvar` through Parser `begin` nodes with
//! one child: in Prism, a `ParenthesesNode` whose body is a one-statement
//! `StatementsNode` (the parentheses of `def ($0).foo` have a bare body and
//! no `begin` in Parser) and an `EmbeddedStatementsNode` (`#{...}`) with one
//! statement. The parent of what it reaches decides the replacement: an
//! interpolated string (`dstr`, `%W` elements included), backtick string
//! (`xstr`) or regexp (`regexp`, `match_current_line` included) keeps the
//! interpolation, anything else (an interpolated symbol too) gets the bare
//! name.
//!
//! `RequireLibrary#ensure_required` (with `RequireEnglish`, once per file,
//! in visit order, only for offenses whose corrector block runs) depends on
//! Parser's root node: a `begin` when the program has several statements or
//! is one parenthesized expression (its statements are then the root's
//! children), the only statement otherwise. With a `begin` root, nothing is
//! inserted when an earlier top-level statement is `require 'English'`, and
//! later ones are removed with their whole lines; otherwise
//! `require 'English'\n` goes before the root's first child (before the root
//! when it is no `begin`). When the climb reaches a parenthesized root
//! itself, the insertion falls inside the replaced range and upstream raises
//! `Parser::ClobberingError`, reproduced as a cop error.

use super::nodes::{Kind, NodeIndex};
use crate::corrector::{Corrector, CorrectorError};
use crate::offense::{Offense, Severity};
use ruby_prism::{CallNode, GlobalVariableReadNode, Node};

pub const COP_NAME: &str = "Style/SpecialGlobalVars";

/// This cop's entry ([`super::Cop`]).
pub const COP: super::Cop = super::Cop {
    status: super::Status::Verified,
    native: Some(&SpecialGlobalVars),
    notes: "0 diffs: spec corpus (4 groups), 10 corpus variants (copdiff + difftest), -a/-A difftests (corpus + spec mini corpus), fixtures for all 3 EnforcedStyles x RequireEnglish true/false x TargetRubyVersion 2.6/3.4 with -a/-A (every perl/English name, ARGV/$ARGV, dstr/xstr/regexp/%W/dsym/heredoc interpolation incl. #$x and #{($x)}, require 'English' before/after/Kernel./::Kernel., nested require, paren-root ClobberingError, alias/assignment/defined?, csend, _1/it blocks, def ($0).foo, disable/enable directives, CRLF, binary and euc-jp encodings), invalid EnforcedStyle, SafeAutoCorrect true, --preview",
};

/// Each Perl-style variable with its `English` names, as `ENGLISH_VARS`.
const VARS: &[(&str, &[&str])] = &[
    ("$:", &["$LOAD_PATH"]),
    ("$\"", &["$LOADED_FEATURES"]),
    ("$0", &["$PROGRAM_NAME"]),
    ("$!", &["$ERROR_INFO"]),
    ("$@", &["$ERROR_POSITION"]),
    ("$;", &["$FIELD_SEPARATOR", "$FS"]),
    ("$,", &["$OUTPUT_FIELD_SEPARATOR", "$OFS"]),
    ("$/", &["$INPUT_RECORD_SEPARATOR", "$RS"]),
    ("$\\", &["$OUTPUT_RECORD_SEPARATOR", "$ORS"]),
    ("$.", &["$INPUT_LINE_NUMBER", "$NR"]),
    ("$_", &["$LAST_READ_LINE"]),
    ("$>", &["$DEFAULT_OUTPUT"]),
    ("$<", &["$DEFAULT_INPUT"]),
    ("$$", &["$PROCESS_ID", "$PID"]),
    ("$?", &["$CHILD_STATUS"]),
    ("$~", &["$LAST_MATCH_INFO"]),
    ("$=", &["$IGNORECASE"]),
    ("$*", &["$ARGV", "ARGV"]),
];

/// `NON_ENGLISH_VARS`: names that need no `English`.
const NON_ENGLISH: &[&str] = &["$LOAD_PATH", "$LOADED_FEATURES", "$PROGRAM_NAME", "ARGV"];

const CLOBBERING_CLASS: &str = "Parser::ClobberingError";
const CLOBBERING_MESSAGE: &str = "Parser::Source::TreeRewriter detected clobbering";

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum Style {
    English,
    Perl,
    BuiltinEnglish,
}

impl Style {
    /// `preferred_names(global)` (`STYLE_VARS_MAP[style][global]`).
    fn preferred(self, global: &str) -> Option<Vec<&'static str>> {
        for &(perl, english) in VARS {
            let builtin = NON_ENGLISH.contains(&english[0]);
            if perl == global {
                return Some(match self {
                    Style::English => english.to_vec(),
                    Style::BuiltinEnglish if builtin => vec![english[0]],
                    _ => vec![perl],
                });
            }
            if let Some(&name) = english.iter().find(|&&e| e == global) {
                return Some(match self {
                    Style::English => vec![name],
                    Style::BuiltinEnglish if builtin && name == english[0] => vec![name],
                    _ => vec![perl],
                });
            }
        }
        None
    }
}

pub struct SpecialGlobalVars;

#[derive(Debug, Clone, Copy)]
pub struct Settings {
    pub style: Style,
    pub require_english: bool,
    pub correction_safe: bool,
}

impl super::NativeCop for SpecialGlobalVars {
    fn name(&self) -> &'static str {
        COP_NAME
    }

    fn configure(
        &self,
        cop_config: &crate::config::CopConfig,
        _config: &crate::config::Config,
    ) -> Result<Box<dyn super::ConfiguredCop>, String> {
        let style = match cop_config.str("EnforcedStyle") {
            Some("use_english_names") => Style::English,
            Some("use_perl_names") => Style::Perl,
            Some("use_builtin_english_names") => Style::BuiltinEnglish,
            _ => {
                return Err(format!(
                    "unsupported EnforcedStyle {:?}",
                    cop_config.get("EnforcedStyle").map(|v| v.inspect())
                ));
            }
        };
        let truthy = |key: &str| cop_config.get(key).is_none_or(|v| v.truthy());
        Ok(Box::new(Settings {
            style,
            require_english: cop_config.get("RequireEnglish").is_some_and(|v| v.truthy()),
            correction_safe: truthy("Safe") && truthy("SafeAutoCorrect"),
        }))
    }

    fn native_autocorrect(&self) -> bool {
        true
    }
}

impl super::ConfiguredCop for Settings {
    fn investigate(&self, file: &super::FileContext<'_>) -> Vec<Offense> {
        let enabled = |b, e| file.enabled_lines(COP_NAME, b, e);
        let (offenses, errors) = check(
            &file.source.raw,
            &file.parse.node(),
            file.nodes(),
            self,
            &enabled,
        );
        let idx = file.source.line_index();
        for begin in errors {
            let (line, column) = idx.line_col(begin);
            file.cop_error(super::CopError {
                cop: COP_NAME,
                line: Some(line as u64),
                column: Some(column as u64),
                class: CLOBBERING_CLASS.into(),
                message: CLOBBERING_MESSAGE.into(),
            });
        }
        offenses
    }
}

/// The offenses, and the start of each `gvar` whose correction raised
/// `Parser::ClobberingError` (upstream adds no offense for those).
pub fn check<'a, 'pr>(
    src: &'a [u8],
    root: &Node<'_>,
    nodes: &'a NodeIndex<'pr>,
    settings: &'a Settings,
    enabled: &'a dyn Fn(usize, usize) -> bool,
) -> (Vec<Offense>, Vec<usize>) {
    let mut v = Checker {
        src,
        settings,
        enabled,
        root: RootInfo::of(root),
        stack: vec![],
        required_english: false,
        offenses: vec![],
        errors: vec![],
    };
    for (id, node) in nodes.of(Kind::GlobalVariableReadNode) {
        // The old walk's stack: the ancestors it entered (through
        // `visit_branch_node_enter`), outermost first.
        v.stack.clear();
        v.stack.extend(
            nodes
                .ancestors(id)
                .filter(|&a| nodes.entered(a))
                .map(|a| nodes.node(a)),
        );
        v.stack.reverse();
        v.on_gvar(
            &node
                .as_global_variable_read_node()
                .expect("a GlobalVariableReadNode"),
        );
    }
    (v.offenses, v.errors)
}

/// What `ensure_required` needs to know about Parser's root node.
struct RootInfo {
    /// The root's range.
    range: (usize, usize),
    /// The root is a parenthesized expression (a `begin`) rather than the
    /// `begin` of several statements.
    paren: bool,
    /// The root's children when it is a `begin`: each one's range and
    /// whether it is `require 'English'`.
    begin_children: Option<Vec<(usize, usize, bool)>>,
}

impl RootInfo {
    fn of(root: &Node<'_>) -> RootInfo {
        let stmts: Vec<Node<'_>> = root
            .as_program_node()
            .map(|p| p.statements().body().iter().collect())
            .unwrap_or_default();
        let child = |n: &Node<'_>| {
            let loc = n.location();
            (
                loc.start() as usize,
                loc.end() as usize,
                requires_english(n),
            )
        };
        let range = match (stmts.first(), stmts.last()) {
            (Some(f), Some(l)) => (f.location().start() as usize, l.location().end() as usize),
            _ => (0, 0),
        };
        if stmts.len() == 1 {
            if let Some(body) = paren_statements(&stmts[0]) {
                return RootInfo {
                    range,
                    paren: true,
                    begin_children: Some(body.iter().map(child).collect()),
                };
            }
            return RootInfo {
                range,
                paren: false,
                begin_children: None,
            };
        }
        RootInfo {
            range,
            paren: false,
            begin_children: Some(stmts.iter().map(child).collect()),
        }
    }
}

/// The statements of a parenthesized expression that is a Parser `begin`.
fn paren_statements<'pr>(node: &Node<'pr>) -> Option<Vec<Node<'pr>>> {
    let paren = node.as_parentheses_node()?;
    match paren.body() {
        None => Some(vec![]),
        Some(body) => body.as_statements_node().map(|s| s.body().iter().collect()),
    }
}

/// `require_library_name?(node, 'English')`: `(send {(const {nil? cbase}
/// :Kernel) nil?} :require (str "English"))`.
fn requires_english(node: &Node<'_>) -> bool {
    let Some(call) = node.as_call_node() else {
        return false;
    };
    is_require_english(&call)
}

fn is_require_english(call: &CallNode<'_>) -> bool {
    if call.name().as_slice() != b"require" || call.block().is_some() || call.is_safe_navigation() {
        return false;
    }
    let receiver_ok = match call.receiver() {
        None => true,
        Some(r) => {
            if let Some(c) = r.as_constant_read_node() {
                c.name().as_slice() == b"Kernel"
            } else if let Some(c) = r.as_constant_path_node() {
                c.parent().is_none() && c.name().is_some_and(|n| n.as_slice() == b"Kernel")
            } else {
                false
            }
        }
    };
    if !receiver_ok {
        return false;
    }
    let Some(args) = call.arguments() else {
        return false;
    };
    let args: Vec<Node<'_>> = args.arguments().iter().collect();
    match args.as_slice() {
        [arg] => arg
            .as_string_node()
            .is_some_and(|s| s.unescaped() == b"English"),
        _ => false,
    }
}

/// The Parser type of the node the correction replaces' parent, as far as
/// `replacement` cares.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
enum ParentKind {
    /// `dstr`, `xstr` or `regexp`.
    Interpolating,
    Other,
}

struct Checker<'a, 'pr> {
    src: &'a [u8],
    settings: &'a Settings,
    enabled: &'a dyn Fn(usize, usize) -> bool,
    root: RootInfo,
    /// The generic (`visit(&Node)`) ancestors of the node being visited.
    stack: Vec<&'a Node<'pr>>,
    /// `@required_english`.
    required_english: bool,
    offenses: Vec<Offense>,
    errors: Vec<usize>,
}

impl<'pr> Checker<'_, 'pr> {
    fn on_gvar(&mut self, node: &GlobalVariableReadNode<'pr>) {
        // `alias $ARGV $*` names the variables, it does not read them.
        if self
            .stack
            .last()
            .is_some_and(|p| p.as_alias_global_variable_node().is_some())
        {
            return;
        }
        let name = String::from_utf8_lossy(node.name().as_slice()).into_owned();
        let style = self.settings.style;
        let Some(preferred) = style.preferred(&name) else {
            return;
        };
        if preferred.contains(&name.as_str()) {
            return;
        }
        let loc = node.location();
        let (begin, end) = (loc.start() as usize, loc.end() as usize);
        let message = message(style, &name, &preferred);
        let corrector = if (self.enabled)(begin, end) {
            match self.correction(begin, end, &preferred) {
                Ok(c) => c,
                Err(_) => {
                    self.errors.push(begin);
                    return;
                }
            }
        } else {
            // `:disabled`: the block does not run, and the runner drops
            // the correction.
            let mut c = Corrector::new(self.src.len());
            let _ = c.replace(begin, end, preferred[0].as_bytes());
            c
        };
        self.offenses.push(Offense {
            cop_name: COP_NAME.to_string(),
            severity: Severity::Convention,
            message,
            begin,
            end,
            correctable: true,
            corrector: Some(corrector),
            correction_safe: self.settings.correction_safe,
            ..Default::default()
        });
    }

    /// `autocorrect(corrector, node, global_var)`.
    fn correction(
        &mut self,
        gvar_begin: usize,
        gvar_end: usize,
        preferred: &[&str],
    ) -> Result<Corrector, CorrectorError> {
        let style = self.settings.style;
        let (range, is_begin, parent) = self.climb(gvar_begin, gvar_end);
        let mut c = Corrector::new(self.src.len());
        if style == Style::English
            && self.settings.require_english
            && !self.required_english
            && !NON_ENGLISH.contains(&preferred[0])
        {
            self.ensure_required(&mut c, range, (gvar_begin, gvar_end))?;
            self.required_english = true;
        }
        let name = preferred[0];
        let replacement = if parent != ParentKind::Interpolating {
            name.to_string()
        } else if style == Style::English {
            if is_begin {
                format!("#{{{name}}}")
            } else {
                format!("{{{name}}}")
            }
        } else {
            format!("#{name}")
        };
        c.replace(range.0, range.1, replacement)?;
        Ok(c)
    }

    /// Climbs from the `gvar` through `begin` parents with one child:
    /// the reached node's range, whether it is a `begin`, and its parent.
    fn climb(&self, begin: usize, end: usize) -> ((usize, usize), bool, ParentKind) {
        let mut range = (begin, end);
        let mut is_begin = false;
        let mut i = self.stack.len();
        loop {
            // The Parser parent: the nearest generic ancestor that is not a
            // `StatementsNode`.
            let mut p = i;
            while p > 0 && self.stack[p - 1].as_statements_node().is_some() {
                p -= 1;
            }
            if p == 0 {
                return (range, is_begin, ParentKind::Other);
            }
            let parent = &self.stack[p - 1];
            let one_child = if let Some(paren) = parent.as_parentheses_node() {
                paren
                    .body()
                    .and_then(|b| b.as_statements_node())
                    .is_some_and(|s| s.body().len() == 1)
            } else if let Some(e) = parent.as_embedded_statements_node() {
                e.statements().is_some_and(|s| s.body().len() == 1)
            } else {
                let mut kind_node = parent;
                if parent.as_embedded_variable_node().is_some() && p >= 2 {
                    kind_node = &self.stack[p - 2];
                }
                let kind = match kind_node {
                    Node::InterpolatedStringNode { .. }
                    | Node::InterpolatedXStringNode { .. }
                    | Node::InterpolatedRegularExpressionNode { .. }
                    | Node::InterpolatedMatchLastLineNode { .. } => ParentKind::Interpolating,
                    _ => ParentKind::Other,
                };
                return (range, is_begin, kind);
            };
            if !one_child {
                return (range, is_begin, ParentKind::Other);
            }
            let loc = parent.location();
            range = (loc.start() as usize, loc.end() as usize);
            is_begin = true;
            i = p - 1;
        }
    }

    /// `ensure_required(corrector, node, 'English')`, `node` at `range`
    /// (the `gvar` at `gvar`, or a `begin` around it).
    fn ensure_required(
        &self,
        c: &mut Corrector,
        range: (usize, usize),
        gvar: (usize, usize),
    ) -> Result<(), CorrectorError> {
        let root = &self.root;
        let is_root = root.paren && range == root.range;
        match &root.begin_children {
            Some(children) if !is_root => {
                // The root's child the node is in: its outermost ancestor
                // (or itself) that is one. Not found by position, because a
                // heredoc's body lies outside its statement's range.
                let ranges = self
                    .stack
                    .iter()
                    .map(|n| {
                        let loc = n.location();
                        (loc.start() as usize, loc.end() as usize)
                    })
                    .chain(std::iter::once(gvar));
                let Some(x) = ranges
                    .filter_map(|r| children.iter().position(|&(b, e, _)| (b, e) == r))
                    .next()
                else {
                    return Ok(());
                };
                if children[..x].iter().any(|&(_, _, req)| req) {
                    return Ok(());
                }
                for &(b, e, req) in &children[x + 1..] {
                    if req {
                        let (wb, we) = self.whole_lines(b, e);
                        c.remove(wb, we)?;
                    }
                }
                c.insert_before(children[0].0, children[0].1, "require 'English'\n")?;
            }
            Some(children) => {
                if let Some(&(b, e, _)) = children.first() {
                    c.insert_before(b, e, "require 'English'\n")?;
                }
            }
            None => {
                c.insert_before(root.range.0, root.range.1, "require 'English'\n")?;
            }
        }
        Ok(())
    }

    /// `range_by_whole_lines(range, include_final_newline: true)`.
    fn whole_lines(&self, begin: usize, end: usize) -> (usize, usize) {
        let src = self.src;
        let start = src[..begin]
            .iter()
            .rposition(|&b| b == b'\n')
            .map_or(0, |i| i + 1);
        let stop = src[end..]
            .iter()
            .position(|&b| b == b'\n')
            .map_or(src.len(), |i| end + i + 1);
        (start, stop)
    }
}

fn message(style: Style, global: &str, preferred: &[&str]) -> String {
    if style != Style::English {
        return format!("Prefer `{}` over `{global}`.", preferred[0]);
    }
    let (regular, english): (Vec<&str>, Vec<&str>) =
        preferred.iter().partition(|v| NON_ENGLISH.contains(v));
    let english = english.join("` or `");
    let regular = regular.join("` or `");
    if regular.is_empty() {
        format!(
            "Prefer `{english}` from the stdlib 'English' module (don't forget to require it) over `{global}`."
        )
    } else if english.is_empty() {
        format!("Prefer `{regular}` over `{global}`.")
    } else {
        format!(
            "Prefer `{english}` from the stdlib 'English' module (don't forget to require it) or `{regular}` over `{global}`."
        )
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    fn settings(style: Style) -> Settings {
        Settings {
            style,
            require_english: true,
            correction_safe: false,
        }
    }

    /// Each offense's source and corrected file, plus the error positions.
    fn run(src: &str, style: Style) -> (Vec<(String, String)>, Vec<usize>) {
        let result = ruby_prism::parse(src.as_bytes());
        assert!(result.errors().next().is_none(), "syntax error in {src:?}");
        let root = result.node();
        let nodes = NodeIndex::build(&root);
        let (offenses, errors) = check(src.as_bytes(), &root, &nodes, &settings(style), &|_, _| {
            true
        });
        let out = offenses
            .into_iter()
            .map(|o| {
                let fixed = o.corrector.unwrap().rewrite(src.as_bytes());
                (
                    src[o.begin..o.end].to_string(),
                    String::from_utf8(fixed).unwrap(),
                )
            })
            .collect();
        (out, errors)
    }

    #[test]
    fn preferred_names() {
        let e = Style::English;
        assert_eq!(e.preferred("$*"), Some(vec!["$ARGV", "ARGV"]));
        assert_eq!(e.preferred("$FS"), Some(vec!["$FS"]));
        assert_eq!(Style::Perl.preferred("$FS"), Some(vec!["$;"]));
        let b = Style::BuiltinEnglish;
        assert_eq!(b.preferred("$0"), Some(vec!["$PROGRAM_NAME"]));
        assert_eq!(b.preferred("$PROGRAM_NAME"), Some(vec!["$PROGRAM_NAME"]));
        assert_eq!(b.preferred("$ARGV"), Some(vec!["$*"]));
        assert_eq!(b.preferred("$stdout"), None);
    }

    #[test]
    fn messages() {
        let e = Style::English;
        assert_eq!(
            message(e, "$*", &e.preferred("$*").unwrap()),
            "Prefer `$ARGV` from the stdlib 'English' module (don't forget to require it) or `ARGV` over `$*`."
        );
        assert_eq!(
            message(e, "$:", &e.preferred("$:").unwrap()),
            "Prefer `$LOAD_PATH` over `$:`."
        );
    }

    #[test]
    fn corrections() {
        let e = Style::English;
        let (o, _) = run(
            "x = 1\nputs \"#{$!} #$; #{($0)}\"\nrequire \"English\"\n",
            e,
        );
        assert_eq!(o.len(), 3);
        assert_eq!(
            o[0].1,
            "require 'English'\nx = 1\nputs \"#{$ERROR_INFO} #$; #{($0)}\"\n"
        );
        assert_eq!(
            o[1].1,
            "x = 1\nputs \"#{$!} #{$FIELD_SEPARATOR} #{($0)}\"\nrequire \"English\"\n"
        );
        assert_eq!(
            o[2].1,
            "x = 1\nputs \"#{$!} #$; #{$PROGRAM_NAME}\"\nrequire \"English\"\n"
        );
        let (o, _) = run("require 'English'\nputs $!\n", e);
        assert_eq!(o[0].1, "require 'English'\nputs $ERROR_INFO\n");
        let (o, _) = run("class Foo\n  $!\nend\n", e);
        assert_eq!(o[0].1, "require 'English'\nclass Foo\n  $ERROR_INFO\nend\n");
        let (o, _) = run("(($!; foo))\n", e);
        assert_eq!(o[0].1, "(require 'English'\n($ERROR_INFO; foo))\n");
        let (o, _) = run("def ($0).foo; end\nalias $a $!\n:\"#{$0}\"", e);
        assert_eq!(o.len(), 2);
        assert_eq!(o[1].1, "def ($0).foo; end\nalias $a $!\n:\"$PROGRAM_NAME\"");
        let (o, _) = run("puts \"#{$LOAD_PATH}\"\n", Style::Perl);
        assert_eq!(o[0].1, "puts \"#$:\"\n");
    }

    #[test]
    fn clobbering() {
        let (o, errors) = run("($!)\n", Style::English);
        assert!(o.is_empty());
        assert_eq!(errors, vec![1]);
    }
}
