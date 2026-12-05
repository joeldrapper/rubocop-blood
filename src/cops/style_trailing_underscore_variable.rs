//! `Style/TrailingUnderscoreVariable`, matched directly on Prism's AST.
//!
//! Upstream (rubocop 1.92.3) has one callback, `on_masgn`: every Parser
//! `masgn` is a Prism `MultiWriteNode`. Its `mlhs` is rebuilt from Prism:
//!
//! * The variables are `lefts`, `rest` and `rights`, minus the
//!   `ImplicitRestNode` Prism keeps for a trailing comma (`a, = foo`), which
//!   Parser drops.
//! * Without parentheses the `mlhs` spans its first to last variable (a
//!   trailing comma is outside); with them it spans the parentheses.
//! * Parser collapses doubled parentheses: `((a, b))` is one `mlhs` with
//!   `a` and `b`, located at the outer parentheses (`Builder#begin` and
//!   `#multi_lhs` splat the inner `mlhs`'s children). Prism keeps a
//!   `MultiTargetNode` whose only child is another one; we unwrap it. A
//!   trailing comma (`((a, b),)`) keeps both groups in Parser too.
//! * Under `parser_prism` (the default from Ruby 3.3) Prism's translator
//!   collapses nothing in a nested group, and only one level for the whole
//!   left-hand side (`visit_multi_write_node`, again not with a trailing
//!   comma): `a, ((b, _)) = foo` has an `mlhs` inside an `mlhs`.
//!
//! A variable can start the trailing run of unneeded ones when it is an
//! `lvasgn` (`LocalVariableTargetNode`) or a `splat` of one whose name is
//! `_` (`AllowNamedUnderscoreVariables: true`) or starts with `_`. Any other
//! `splat` (`*`, `*@a`, `*a.b`) never qualifies: its first child is not a
//! symbol starting with `_`.
//!
//! Quirk reproduced: `splat_variable_before?` finds the first offense with
//! `reverse_index`, i.e. `Array#index` on the reversed list, which compares
//! nodes structurally. A `_` that occurs again later is found at its last
//! occurrence, so `a, _, *_, _ = foo` sees the `*_` "before" the offense and
//! registers nothing.
//!
//! Quirk reproduced: under Parser, for doubled parentheses (`a, ((b, _)) = foo`) the
//! range ends before the outer `)`, so the inner `)` is removed too and the
//! correction does not parse (upstream's loop then stops).

use crate::corrector::Corrector;
use crate::offense::{Edit, Offense, Severity};
use ruby_prism::{Location, MultiWriteNode, Node, NodeList, Visit};

pub const COP_NAME: &str = "Style/TrailingUnderscoreVariable";
pub const COP: super::Cop = super::Cop {
    native: Some(&TrailingUnderscoreVariable),
    status: super::Status::Verified,
    notes: "0 diffs: spec corpus, 12-dir corpus, rubocop spec suite (54), AllowNamedUnderscoreVariables true/false on repos (2.7, 3.4) and edge files (2.7, 3.3, 3.4 parser_prism and parser_whitequark, CRLF, multibyte, heredoc, &., numblock/itblock, nested/doubled parens), -a/-A on repos and minicorpus (61); parser_prism keeps nested doubled-paren groups (Prism translator), Parser collapses them (and its correction also removes the inner `)`); structural `reverse_index` kept (`a, _, *_, _ = foo` accepted)",
};

/// The native-cop hook ([`super::NativeCop`]).
pub struct TrailingUnderscoreVariable;

impl super::NativeCop for TrailingUnderscoreVariable {
    fn name(&self) -> &'static str {
        COP_NAME
    }

    fn configure(
        &self,
        cop_config: &crate::config::CopConfig,
        config: &crate::config::Config,
    ) -> Result<Box<dyn super::ConfiguredCop>, String> {
        Ok(Box::new(Configured {
            allow_named: cop_config
                .get("AllowNamedUnderscoreVariables")
                .is_some_and(|v| v.truthy()),
            prism: matches!(config.parser_engine().as_str(), "parser_prism" | "prism"),
        }))
    }

    fn native_autocorrect(&self) -> bool {
        true
    }
}

struct Configured {
    /// `AllowNamedUnderscoreVariables` (truthiness, as upstream tests it).
    allow_named: bool,
    /// Parsed with Prism's Parser translation (see the module docs).
    prism: bool,
}

impl super::ConfiguredCop for Configured {
    fn investigate(&self, file: &super::FileContext<'_>) -> Vec<Offense> {
        let mut v = Checker {
            source: file.source,
            src: &file.source.raw,
            buffer: std::cell::OnceCell::new(),
            allow_named: self.allow_named,
            prism: self.prism,
            offenses: vec![],
        };
        v.visit(&file.parse.node());
        v.offenses
    }
}

const MSG_PREFIX: &str = "Do not use trailing `_`s in parallel assignment. Prefer `";

/// A Parser `mlhs`, rebuilt from Prism.
struct Mlhs<'pr> {
    begin: usize,
    end: usize,
    /// `Util.parentheses?`: the `mlhs` ends with `)`.
    parens: bool,
    vars: Vec<Node<'pr>>,
}

/// How a group holding only another group (`((a, b))`) is collapsed.
#[derive(Clone, Copy, PartialEq)]
enum Collapse {
    /// Parser: every level.
    All,
    /// Prism's translator, for the whole left-hand side: one level.
    Once,
    /// Prism's translator, for a nested group: none.
    None,
}

impl<'pr> Mlhs<'pr> {
    fn build(
        collapse: Collapse,
        lparen: Option<Location<'pr>>,
        rparen: Option<Location<'pr>>,
        lefts: NodeList<'pr>,
        rest: Option<Node<'pr>>,
        rights: NodeList<'pr>,
    ) -> Mlhs<'pr> {
        let mut vars: Vec<Node<'pr>> = lefts.iter().collect();
        // A trailing comma (`((a, b),)`) keeps the inner group.
        let trailing_comma = rest
            .as_ref()
            .is_some_and(|r| r.as_implicit_rest_node().is_some());
        if let Some(r) = rest
            && r.as_implicit_rest_node().is_none()
        {
            vars.push(r);
        }
        vars.extend(rights.iter());
        if let (Some(l), Some(r)) = (lparen, rparen) {
            // `((a, b))`: Parser's `mlhs` holds the inner group's children.
            if collapse != Collapse::None
                && vars.len() == 1
                && !trailing_comma
                && let Some(inner) = vars[0].as_multi_target_node()
            {
                let next = if collapse == Collapse::All {
                    Collapse::All
                } else {
                    Collapse::None
                };
                let inner = Mlhs::target(&inner, next);
                return Mlhs {
                    begin: l.start() as usize,
                    end: r.end() as usize,
                    parens: true,
                    vars: inner.vars,
                };
            }
            return Mlhs {
                begin: l.start() as usize,
                end: r.end() as usize,
                parens: true,
                vars,
            };
        }
        let begin = vars.first().map_or(0, |v| v.location().start() as usize);
        let end = vars.last().map_or(0, |v| v.location().end() as usize);
        Mlhs {
            begin,
            end,
            parens: false,
            vars,
        }
    }

    fn target(node: &ruby_prism::MultiTargetNode<'pr>, collapse: Collapse) -> Mlhs<'pr> {
        Mlhs::build(
            collapse,
            node.lparen_loc(),
            node.rparen_loc(),
            node.lefts(),
            node.rest(),
            node.rights(),
        )
    }
}

/// The top-level `masgn` an offense is reported for.
struct Masgn {
    begin: usize,
    end: usize,
    /// `node.loc.operator.begin_pos`.
    operator: usize,
    /// `rhs.source_range.begin_pos`.
    rhs_begin: usize,
    /// `rhs.array_type? && !rhs.bracketed?`.
    rhs_bare_array: bool,
}

/// One unneeded range and its replacement.
struct Unneeded {
    begin: usize,
    end: usize,
    replacement: &'static str,
}

struct Checker<'a> {
    source: &'a crate::source::SourceFile,
    src: &'a [u8],
    /// [`crate::source::SourceFile::buffer_source`], computed on first use.
    buffer: std::cell::OnceCell<Option<(Vec<u8>, Vec<u32>)>>,
    allow_named: bool,
    prism: bool,
    offenses: Vec<Offense>,
}

/// The name of an `lvasgn` (`LocalVariableTargetNode`).
fn lvasgn_name<'n>(node: &Node<'n>) -> Option<&'n [u8]> {
    node.as_local_variable_target_node()
        .map(|n| n.name().as_slice())
}

impl Checker<'_> {
    /// `Node#source` of the raw range `begin..end`, as Parser's buffer holds
    /// it (UTF-8, CRLF as LF).
    fn buffer_slice(&self, begin: usize, end: usize) -> Vec<u8> {
        match self.buffer.get_or_init(|| self.source.buffer_source()) {
            None => self.src[begin..end].to_vec(),
            Some((buf, map)) => {
                let at = |raw: usize| map.partition_point(|&r| (r as usize) < raw);
                buf[at(begin)..at(end)].to_vec()
            }
        }
    }

    /// Whether `var` may be part of the trailing run of unneeded variables
    /// (`find_first_possible_offense`'s loop body).
    fn qualifies(&self, var: &Node<'_>) -> bool {
        let name = match var.as_splat_node() {
            Some(splat) => splat.expression().as_ref().and_then(lvasgn_name),
            None => lvasgn_name(var),
        };
        let Some(name) = name else {
            return false;
        };
        if self.allow_named {
            name == b"_"
        } else {
            name.starts_with(b"_")
        }
    }

    /// `find_first_offense`: the index of the first variable of the trailing
    /// run.
    fn find_first_offense(&self, vars: &[Node<'_>]) -> Option<usize> {
        let mut first = None;
        for (i, var) in vars.iter().enumerate().rev() {
            if !self.qualifies(var) {
                break;
            }
            first = Some(i);
        }
        let first = first?;
        // `reverse_index`: the last variable structurally equal to the
        // offense (an `lvasgn` of the same name; a `splat` is unique).
        let index = match lvasgn_name(&vars[first]) {
            Some(name) => vars
                .iter()
                .rposition(|v| lvasgn_name(v) == Some(name))
                .unwrap_or(first),
            None => first,
        };
        if vars[..index].iter().any(|v| v.as_splat_node().is_some()) {
            return None;
        }
        Some(first)
    }

    /// `unneeded_ranges`: the children's ranges, then the group's own.
    fn unneeded_ranges(&self, mlhs: &Mlhs<'_>, masgn: Option<&Masgn>, out: &mut Vec<Unneeded>) {
        for var in &mlhs.vars {
            if let Some(target) = var.as_multi_target_node() {
                let collapse = if self.prism {
                    Collapse::None
                } else {
                    Collapse::All
                };
                self.unneeded_ranges(&Mlhs::target(&target, collapse), None, out);
            }
        }
        if let Some(u) = self.main_node_offense(mlhs, masgn) {
            out.push(u);
        }
    }

    fn main_node_offense(&self, mlhs: &Mlhs<'_>, masgn: Option<&Masgn>) -> Option<Unneeded> {
        let first = self.find_first_offense(&mlhs.vars)?;
        let var = mlhs.vars[first].location();
        if first == 0 {
            // `unused_range`.
            return Some(match masgn {
                None => Unneeded {
                    begin: mlhs.begin,
                    end: mlhs.end,
                    replacement: "_",
                },
                Some(m) => Unneeded {
                    begin: mlhs.begin,
                    end: m.rhs_begin,
                    replacement: if m.rhs_bare_array { "[" } else { "" },
                },
            });
        }
        if mlhs.parens {
            // `range_for_parentheses`: one character before the variable to
            // one before the closing parenthesis.
            let start = var.start() as usize;
            let begin =
                if start >= 2 && self.src[start - 1] == b'\n' && self.src[start - 2] == b'\r' {
                    start - 2
                } else {
                    start - 1
                };
            return Some(Unneeded {
                begin,
                end: mlhs.end - 1,
                replacement: "",
            });
        }
        // Only a top-level group has no parentheses.
        let m = masgn?;
        Some(Unneeded {
            begin: var.start() as usize,
            end: m.operator,
            replacement: "",
        })
    }

    fn on_masgn(&mut self, node: &MultiWriteNode<'_>) {
        let value = node.value();
        let loc = node.location();
        let masgn = Masgn {
            begin: loc.start() as usize,
            end: loc.end() as usize,
            operator: node.operator_loc().start() as usize,
            rhs_begin: value.location().start() as usize,
            rhs_bare_array: value
                .as_array_node()
                .is_some_and(|a| a.opening_loc().is_none()),
        };
        let collapse = if self.prism {
            Collapse::Once
        } else {
            Collapse::All
        };
        let mlhs = Mlhs::build(
            collapse,
            node.lparen_loc(),
            node.rparen_loc(),
            node.lefts(),
            node.rest(),
            node.rights(),
        );
        let mut ranges = vec![];
        self.unneeded_ranges(&mlhs, Some(&masgn), &mut ranges);
        for u in ranges {
            let closing: &[u8] = if u.replacement == "[" { b"]" } else { b"" };
            let mut good = self.buffer_slice(masgn.begin, u.begin);
            good.extend_from_slice(u.replacement.as_bytes());
            good.extend(self.buffer_slice(u.end, masgn.end));
            good.extend_from_slice(closing);
            // The buffer's text (binary bytes in a binary source).
            let good = crate::source::Quote::of_bytes(&good, self.source.encoding().is_binary());
            let message = format!("{MSG_PREFIX}{}`.", good.text);
            let message_state = good.state(crate::rstring::State::FORMATTED_BINARY);

            let mut c = Corrector::new(self.src.len());
            let _ = c.replace(u.begin, u.end, u.replacement.as_bytes().to_vec());
            if !closing.is_empty() {
                let _ = c.insert_after(masgn.begin, masgn.end, closing.to_vec());
            }
            self.add(u.begin, u.end, message, c);
            if let Some(o) = self
                .offenses
                .last_mut()
                .filter(|o| o.begin == u.begin && o.end == u.end)
            {
                o.message_state = message_state;
            }
        }
    }

    fn add(&mut self, begin: usize, end: usize, message: String, corrector: Corrector) {
        // `add_offense` drops a second offense at the same range.
        if self
            .offenses
            .iter()
            .any(|o| o.begin == begin && o.end == end)
        {
            return;
        }
        let edits = corrector
            .as_replacements()
            .into_iter()
            .map(|(begin, end, replacement)| Edit {
                begin,
                end,
                replacement,
                replacement_json: None,
            })
            .collect();
        self.offenses.push(Offense {
            cop_name: COP_NAME.to_string(),
            severity: Severity::Convention,
            message,
            begin,
            end,
            correctable: true,
            edits,
            corrector: Some(corrector),
            ..Default::default()
        });
    }
}

impl<'pr> Visit<'pr> for Checker<'_> {
    fn visit_multi_write_node(&mut self, node: &MultiWriteNode<'pr>) {
        self.on_masgn(node);
        ruby_prism::visit_multi_write_node(self, node);
    }
}
