//! `Lint/RedundantSplatExpansion`, matched on Prism's AST.
//!
//! Upstream (rubocop 1.92.3) runs `on_splat` on every Parser `splat` whose
//! child is a `str`/`dstr`/`int`/`float`/`array` literal, or `Array.new`
//! (`send`, or a `block` around it). What it does next depends on the
//! splat's Parser parent and grandparent, which Prism spells differently.
//! The walker keeps a stack of Prism ancestors and maps them:
//!
//! * Parser `array` parent = a Prism ArrayNode holding the SplatNode
//!   (bracketed when it has `opening_loc`; `a = *x`, `a, b = *x` and
//!   `a.b = *x` wrap the splat in an implicit ArrayNode, as Parser does),
//!   or a RescueNode's `exceptions`: Parser wraps them in an implicit
//!   `array` whose parent is the `resbody`.
//! * Parser `send`/`csend` parent (`call_type?`) = a Prism CallNode, or an
//!   Index{Target,OperatorWrite,AndWrite,OrWrite}Node (Parser's `[]`/`[]=`
//!   sends), over the ArgumentsNode. Super/Yield/Return/Break/Next over an
//!   ArgumentsNode are Parser `super`/`yield`/`return`/... (not calls).
//! * Parser `when` parent = a Prism WhenNode.
//! * Grandparent `resbody` (`redundant_brackets?`): the rescue's implicit
//!   array above, a node that is the only statement of a RescueNode's
//!   body, or a RescueModifierNode's rescue expression (Parser's resbody
//!   holds that statement directly).
//! * The array's parent for `Array.new` (`!grandparent ||
//!   ASSIGNMENT_TYPES`): no parent = the ArrayNode is the program's only
//!   statement (Parser's root is then the node itself, not a `begin`);
//!   assignment = Local/Instance/Class/Global/Constant/ConstantPath
//!   WriteNode (`lvasgn`...`casgn`; not op-assign or `masgn`).
//! * Literals: StringNode/InterpolatedStringNode (`str`/`dstr`, heredocs
//!   included), IntegerNode/FloatNode, SourceFileNode (`__FILE__` is a
//!   `str`) and SourceLineNode (`__LINE__` is an `int`); rational and
//!   imaginary numbers and xstrings are other Parser types. Under
//!   parser_whitequark a spaced sign (`- 1`, `+ 1.5`) is part of the
//!   `int`/`float` literal, while Prism has a `-@`/`+@` CallNode on it
//!   (`util::signed_numeric`); parser_prism keeps the call, as Prism does.
//! * `Array.new` = a non-`&.` CallNode `new` on `Array`/`::Array`; with a
//!   literal block it is a Parser `block` only for an ordinary block
//!   (`numblock`/`itblock`, from target Ruby 2.7/3.4, match neither
//!   alternative of the pattern).
//!
//! Corrections are single `replace` calls (`edits`), the `Array.new` one
//! replacing the whole parent array (dropping its other elements, as
//! upstream does). Source copied into them goes through `buffer_bytes`
//! (Parser's buffer: transcoded, CRLF as LF).

use super::util::{BlockKind, block_kind, is_global_const, literal_block, offense, signed_numeric};
use crate::config::{Config, CopConfig};
use crate::offense::{Edit, Offense, Severity};
use ruby_prism::{Node, SplatNode, Visit};

pub const COP_NAME: &str = "Lint/RedundantSplatExpansion";

pub const COP: super::Cop = super::Cop {
    status: super::Status::Verified,
    native: Some(&RedundantSplatExpansion),
    notes: "0 diffs: spec corpus, 5 repos (own + default config), AllowPercentLiteralArrayArgument: false, edge files at Ruby 2.7 and 3.4, CRLF and Latin-1/Shift_JIS/binary files; autocorrect -a/-A on rails/mastodon/discourse and -A on specs",
};

const MSG: &str = "Replace splat expansion with comma separated values.";
const ARRAY_PARAM_MSG: &str = "Pass array contents as separate arguments.";

pub struct RedundantSplatExpansion;

pub struct Cfg {
    allow_percent_literal: bool,
    numblock: bool,
    itblock: bool,
    /// parser_whitequark folds `- 1`/`+ 1.5` into one numeric literal.
    whitequark: bool,
}

impl super::NativeCop for RedundantSplatExpansion {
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
        // `cop_config.fetch('AllowPercentLiteralArrayArgument', true)`, used
        // for its truthiness.
        let allow_percent_literal = cop_config
            .get("AllowPercentLiteralArrayArgument")
            .is_none_or(|v| v.truthy());
        let ruby = config.target_ruby_version();
        Ok(Box::new(Cfg {
            allow_percent_literal,
            whitequark: config.parser_engine() != "parser_prism",
            numblock: ruby >= 2.7,
            itblock: config.it_block(),
        }))
    }
}

impl super::ConfiguredCop for Cfg {
    fn investigate(&self, file: &super::FileContext<'_>) -> Vec<Offense> {
        let mut w = Walker {
            cfg: self,
            src: file.source,
            stack: vec![],
            offenses: vec![],
        };
        w.visit(&file.parse.node());
        w.offenses
    }
}

/// Where the Parser `array` holding the splat sits.
#[derive(Clone, Copy, PartialEq, Eq)]
enum ArrayParent {
    /// No parent (the root) or an assignment (`ASSIGNMENT_TYPES`).
    RootOrAssignment,
    /// A `resbody`.
    Resbody,
    Other,
}

/// The splat's Parser parent.
#[derive(Clone, Copy)]
enum Parent {
    Array {
        bracketed: bool,
        begin: usize,
        end: usize,
        count: usize,
        parent: ArrayParent,
    },
    Call,
    When,
    /// Any other node; whether that node's parent is a `resbody`.
    Other {
        resbody: bool,
    },
}

/// The literal the pattern captures.
enum Expanded<'pr> {
    /// `str`/`dstr`/`int`/`float`.
    Literal,
    Array(ruby_prism::ArrayNode<'pr>),
    /// `Array.new` (`send`), or with a block (`block`).
    ArrayNew {
        block: bool,
    },
}

struct Walker<'a, 'pr> {
    cfg: &'a Cfg,
    src: &'a crate::source::SourceFile,
    stack: Vec<Node<'pr>>,
    offenses: Vec<Offense>,
}

fn range(node: &Node<'_>) -> (usize, usize) {
    let l = node.location();
    (l.start() as usize, l.end() as usize)
}

fn is_assignment(node: &Node<'_>) -> bool {
    matches!(
        node,
        Node::LocalVariableWriteNode { .. }
            | Node::InstanceVariableWriteNode { .. }
            | Node::ClassVariableWriteNode { .. }
            | Node::GlobalVariableWriteNode { .. }
            | Node::ConstantWriteNode { .. }
            | Node::ConstantPathWriteNode { .. }
    )
}

fn is_index_call(node: &Node<'_>) -> bool {
    matches!(
        node,
        Node::CallNode { .. }
            | Node::IndexTargetNode { .. }
            | Node::IndexOperatorWriteNode { .. }
            | Node::IndexAndWriteNode { .. }
            | Node::IndexOrWriteNode { .. }
    )
}

impl<'pr> Walker<'_, 'pr> {
    /// The Prism ancestor `n` levels above the splat (1 = its parent).
    fn up(&self, n: usize) -> Option<&Node<'pr>> {
        // The splat itself is on top of the stack.
        self.stack.len().checked_sub(n + 1).map(|i| &self.stack[i])
    }

    /// Whether the node `n` levels up is the only statement of a rescue
    /// clause's body (its Parser parent is then the `resbody`).
    fn sole_rescue_statement(&self, n: usize) -> bool {
        // `x rescue y`: Parser's resbody holds `y` directly.
        if let (Some(node), Some(m)) = (
            self.up(n),
            self.up(n + 1).and_then(|m| m.as_rescue_modifier_node()),
        ) {
            return range(&m.rescue_expression()) == range(node);
        }
        let Some(stmts) = self.up(n + 1).and_then(|s| s.as_statements_node()) else {
            return false;
        };
        stmts.body().iter().count() == 1
            && self.up(n + 2).is_some_and(|r| r.as_rescue_node().is_some())
    }

    /// The Parser parent of the ArrayNode `n` levels up.
    fn array_parent(&self, n: usize) -> ArrayParent {
        let Some(p) = self.up(n + 1) else {
            return ArrayParent::RootOrAssignment;
        };
        if is_assignment(p) {
            return ArrayParent::RootOrAssignment;
        }
        if let Some(stmts) = p.as_statements_node()
            && stmts.body().iter().count() == 1
        {
            match self.up(n + 2) {
                Some(Node::ProgramNode { .. }) => return ArrayParent::RootOrAssignment,
                Some(Node::RescueNode { .. }) => return ArrayParent::Resbody,
                _ => {}
            }
        }
        ArrayParent::Other
    }

    fn parent(&self) -> Option<Parent> {
        let p = self.up(1)?;
        Some(match p {
            Node::ArrayNode { .. } => {
                let a = p.as_array_node().unwrap();
                let (begin, end) = range(p);
                Parent::Array {
                    bracketed: a.opening_loc().is_some() && a.closing_loc().is_some(),
                    begin,
                    end,
                    count: a.elements().iter().count(),
                    parent: self.array_parent(1),
                }
            }
            Node::RescueNode { .. } => {
                let r = p.as_rescue_node().unwrap();
                let exceptions: Vec<Node<'pr>> = r.exceptions().iter().collect();
                let begin = exceptions[0].location().start() as usize;
                let end = exceptions[exceptions.len() - 1].location().end() as usize;
                Parent::Array {
                    bracketed: false,
                    begin,
                    end,
                    count: exceptions.len(),
                    parent: ArrayParent::Resbody,
                }
            }
            Node::WhenNode { .. } => Parent::When,
            Node::ArgumentsNode { .. } => match self.up(2) {
                Some(c) if is_index_call(c) => Parent::Call,
                Some(_) => Parent::Other {
                    resbody: self.sole_rescue_statement(2),
                },
                None => Parent::Other { resbody: false },
            },
            _ => Parent::Other {
                resbody: self.sole_rescue_statement(1),
            },
        })
    }

    fn expanded(&self, child: &Node<'pr>) -> Option<Expanded<'pr>> {
        match child {
            Node::StringNode { .. }
            | Node::InterpolatedStringNode { .. }
            | Node::SourceFileNode { .. }
            | Node::IntegerNode { .. }
            | Node::FloatNode { .. }
            | Node::SourceLineNode { .. } => Some(Expanded::Literal),
            Node::ArrayNode { .. } => Some(Expanded::Array(child.as_array_node().unwrap())),
            Node::CallNode { .. } => {
                let call = child.as_call_node().unwrap();
                // `*- 1`: Parser (not Prism's translation) lexes the spaced
                // sign into the `int`/`float`; a folded `rational` or
                // `complex` matches no alternative.
                if self.cfg.whitequark
                    && signed_numeric(&call).is_some_and(|r| {
                        r.as_integer_node().is_some() || r.as_float_node().is_some()
                    })
                {
                    return Some(Expanded::Literal);
                }
                if call.is_safe_navigation()
                    || call.name().as_slice() != b"new"
                    || !call
                        .receiver()
                        .is_some_and(|r| is_global_const(&r, &[b"Array"]))
                {
                    return None;
                }
                match literal_block(&call) {
                    None => Some(Expanded::ArrayNew { block: false }),
                    Some(b) => {
                        let plain = match block_kind(&b) {
                            BlockKind::Block => true,
                            BlockKind::Numblock => !self.cfg.numblock,
                            BlockKind::Itblock => !self.cfg.itblock,
                        };
                        plain.then_some(Expanded::ArrayNew { block: true })
                    }
                }
            }
            _ => None,
        }
    }

    fn on_splat(&mut self, node: &SplatNode<'pr>) {
        let Some(child) = node.expression() else {
            return;
        };
        let Some(expanded) = self.expanded(&child) else {
            return;
        };
        let Some(parent) = self.parent() else {
            return;
        };
        let (begin, end) = range(&node.as_node());
        let (cbegin, cend) = range(&child);
        let mut child_src = vec![];
        self.src.buffer_bytes(cbegin, cend, &mut child_src);

        let array = match expanded {
            Expanded::ArrayNew { block } => {
                // `redundant_array_new_splat?`
                let Parent::Array {
                    begin: abegin,
                    end: aend,
                    count,
                    parent: aparent,
                    ..
                } = parent
                else {
                    return;
                };
                if !block && count > 1 {
                    return;
                }
                if aparent != ArrayParent::RootOrAssignment {
                    return;
                }
                let edit = Edit {
                    begin: abegin,
                    end: aend,
                    replacement: child_src,
                    replacement_json: None,
                };
                self.add(MSG, begin, end, edit);
                return;
            }
            Expanded::Array(a) => {
                if a.elements().iter().next().is_none() {
                    return;
                }
                Some(a)
            }
            Expanded::Literal => None,
        };

        let method_argument = matches!(parent, Parent::Call);
        let part_of_an_array = matches!(
            parent,
            Parent::Array {
                bracketed: true,
                ..
            }
        );
        let mut message = MSG;
        if let Some(a) = &array
            && (method_argument || part_of_an_array)
        {
            if self.cfg.allow_percent_literal && method_argument {
                let opening = a.opening_loc().map(|l| l.as_slice()).unwrap_or(b"");
                let percent = opening.len() >= 2
                    && opening[0] == b'%'
                    && matches!(opening[1], b'w' | b'W' | b'i' | b'I');
                if percent {
                    return;
                }
            }
            message = ARRAY_PARAM_MSG;
        }

        let edit = match &array {
            None => {
                let mut replacement = child_src;
                if matches!(
                    parent,
                    Parent::Array {
                        bracketed: false,
                        ..
                    }
                ) {
                    replacement.insert(0, b'[');
                    replacement.push(b']');
                }
                Edit {
                    begin,
                    end,
                    replacement,
                    replacement_json: None,
                }
            }
            Some(a) => {
                let resbody = match parent {
                    Parent::Array { parent, .. } => parent == ArrayParent::Resbody,
                    Parent::Other { resbody } => resbody,
                    Parent::Call | Parent::When => false,
                };
                let redundant_brackets = matches!(parent, Parent::When)
                    || method_argument
                    || part_of_an_array
                    || resbody;
                if redundant_brackets {
                    Edit {
                        begin,
                        end,
                        replacement: self.remove_brackets(a),
                        replacement_json: None,
                    }
                } else {
                    let op = node.operator_loc();
                    Edit {
                        begin: op.start() as usize,
                        end: op.end() as usize,
                        replacement: vec![],
                        replacement_json: None,
                    }
                }
            }
        };
        self.add(message, begin, end, edit);
    }

    fn remove_brackets(&self, array: &ruby_prism::ArrayNode<'pr>) -> Vec<u8> {
        let start = array.opening_loc().map(|l| l.as_slice()).unwrap_or(b"");
        let elements: Vec<Vec<u8>> = array
            .elements()
            .iter()
            .map(|e| {
                let (b, e) = range(&e);
                let mut out = vec![];
                self.src.buffer_bytes(b, e, &mut out);
                out
            })
            .collect();
        let (prefix, sep, suffix): (&[u8], &[u8], &[u8]) = if start.starts_with(b"%w") {
            (b"'", b"', '", b"'")
        } else if start.starts_with(b"%W") {
            (b"\"", b"\", \"", b"\"")
        } else if start.starts_with(b"%i") {
            (b":", b", :", b"")
        } else if start.starts_with(b"%I") {
            (b":\"", b"\", :\"", b"\"")
        } else {
            (b"", b", ", b"")
        };
        let mut out = prefix.to_vec();
        out.extend_from_slice(&elements.join(sep));
        out.extend_from_slice(suffix);
        out
    }

    fn add(&mut self, message: &str, begin: usize, end: usize, edit: Edit) {
        if self
            .offenses
            .iter()
            .any(|o| o.begin == begin && o.end == end)
        {
            return;
        }
        self.offenses.push(offense(
            COP_NAME,
            Severity::Warning,
            message.to_string(),
            begin,
            end,
            Some(vec![edit]),
        ));
    }
}

/// The default visitor reaches typed children (a call's ArgumentsNode, a
/// body's StatementsNode, a `begin`'s RescueNode, ...) without
/// `visit_branch_node_enter`; these push them on the ancestor stack, once.
macro_rules! typed_children {
    ($($visit:ident, $ty:ident;)*) => {
        $(
            fn $visit(&mut self, node: &ruby_prism::$ty<'pr>) {
                let n = node.as_node();
                let pushed = !self.stack.last().is_some_and(|top| {
                    matches!(top, Node::$ty { .. }) && range(top) == range(&n)
                });
                if pushed {
                    self.stack.push(n);
                }
                ruby_prism::$visit(self, node);
                if pushed {
                    self.stack.pop();
                }
            }
        )*
    };
}

impl<'pr> Visit<'pr> for Walker<'_, 'pr> {
    fn visit_branch_node_enter(&mut self, node: Node<'pr>) {
        self.stack.push(node);
    }

    fn visit_branch_node_leave(&mut self) {
        self.stack.pop();
    }

    fn visit_splat_node(&mut self, node: &SplatNode<'pr>) {
        self.on_splat(node);
        ruby_prism::visit_splat_node(self, node);
    }

    typed_children! {
        visit_arguments_node, ArgumentsNode;
        visit_statements_node, StatementsNode;
        visit_rescue_node, RescueNode;
        visit_else_node, ElseNode;
        visit_ensure_node, EnsureNode;
        visit_block_node, BlockNode;
        visit_block_argument_node, BlockArgumentNode;
        visit_parameters_node, ParametersNode;
    }
}
