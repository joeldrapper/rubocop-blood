//! `Lint/ReturnInVoidContext`, matched on Prism's AST.
//!
//! Upstream (rubocop 1.92.3) flags the `return` keyword of every `return`
//! with a value whose nearest enclosing `def`/`defs` is a void context
//! (`def initialize`, or any assignment method such as `foo=` or `[]=`), unless
//! some enclosing block, at any depth (even outside that `def`), is a block of
//! `lambda`, `define_method` or `define_singleton_method`. Parser-vs-Prism
//! mapping:
//!
//! * `return` = Prism's ReturnNode; `descendants.any?` = it has `arguments`.
//!   The offense covers `loc.keyword` = `keyword_loc`.
//! * `def`/`defs` = Prism's DefNode, `defs` when it has a receiver.
//!   `void_context?` is `(def_type? && method?(:initialize)) ||
//!   assignment_method?`, where an assignment method is a name ending in `=`
//!   that is not a comparison operator (`==`, `===`, `!=`, `<=`, `>=`). So
//!   `def self.initialize` is not void but `def self.foo=` is.
//! * Parser's `block`/`numblock`/`itblock` wraps its `send`, so the call's
//!   receiver and arguments are inside the block too: in Prism that is a
//!   CallNode (any receiver, `.` or `&.`) whose `block` is a BlockNode, and
//!   everything under that CallNode counts as inside the block. Its
//!   `method_name` is the call's `name`. A lambda literal `-> {}` is Parser's
//!   `(block (lambda) ...)`, method name `lambda` = Prism's LambdaNode.
//!   Blocks of `super`/`zsuper` (`method_name` `super`) never exempt, so they
//!   need no tracking.

use super::util::offense;
use crate::config::{Config, CopConfig};
use crate::offense::{Offense, Severity};
use ruby_prism::{CallNode, DefNode, LambdaNode, ReturnNode, Visit};

pub const COP_NAME: &str = "Lint/ReturnInVoidContext";

pub const COP: super::Cop = super::Cop {
    status: super::Status::Verified,
    native: Some(&ReturnInVoidContext),
    notes: "0 diffs: spec corpus, edge cases (Ruby 2.7 and 3.4, CRLF, EUC-JP and Latin-1 method names), rails/mastodon/discourse/sinatra/rubocop-rspec (own and default config); no options",
};

const COMPARISON_OPERATORS: &[&[u8]] = &[b"==", b"===", b"!=", b"<=", b">=", b">", b"<"];

/// Returning out of these methods' blocks only exits the block itself.
const SCOPE_CHANGING_METHODS: &[&[u8]] = &[b"lambda", b"define_method", b"define_singleton_method"];

pub struct ReturnInVoidContext;

pub struct Cfg;

impl super::NativeCop for ReturnInVoidContext {
    fn name(&self) -> &'static str {
        COP_NAME
    }

    fn configure(
        &self,
        _cop_config: &CopConfig,
        _config: &Config,
    ) -> Result<Box<dyn super::ConfiguredCop>, String> {
        Ok(Box::new(Cfg))
    }
}

impl super::ConfiguredCop for Cfg {
    fn investigate(&self, file: &super::FileContext<'_>) -> Vec<Offense> {
        let mut w = Walker {
            file,
            defs: vec![],
            scope_blocks: 0,
            offenses: vec![],
        };
        w.visit(&file.parse.node());
        w.offenses
    }
}

struct Walker<'f, 'a> {
    file: &'f super::FileContext<'a>,
    /// The enclosing defs, innermost last: the method name when the def is
    /// a void context, `None` otherwise.
    defs: Vec<Option<crate::source::Quote>>,
    /// How many enclosing blocks are scope-changing.
    scope_blocks: usize,
    offenses: Vec<Offense>,
}

fn void_context(def: &DefNode<'_>) -> bool {
    let name = def.name();
    let name = name.as_slice();
    (def.receiver().is_none() && name == b"initialize")
        || (!COMPARISON_OPERATORS.contains(&name) && name.ends_with(b"="))
}

impl<'pr> Visit<'pr> for Walker<'_, '_> {
    fn visit_def_node(&mut self, node: &DefNode<'pr>) {
        // The name as Parser's buffer has it (transcoded), not raw bytes.
        let entry = void_context(node).then(|| {
            let loc = node.name_loc();
            let (b, e) = (loc.start() as usize, loc.end() as usize);
            self.file.source.quote(b, e)
        });
        self.defs.push(entry);
        ruby_prism::visit_def_node(self, node);
        self.defs.pop();
    }

    fn visit_call_node(&mut self, node: &CallNode<'pr>) {
        let scope_changing = node.block().is_some_and(|b| b.as_block_node().is_some())
            && SCOPE_CHANGING_METHODS.contains(&node.name().as_slice());
        self.scope_blocks += usize::from(scope_changing);
        ruby_prism::visit_call_node(self, node);
        self.scope_blocks -= usize::from(scope_changing);
    }

    fn visit_lambda_node(&mut self, node: &LambdaNode<'pr>) {
        self.scope_blocks += 1;
        ruby_prism::visit_lambda_node(self, node);
        self.scope_blocks -= 1;
    }

    fn visit_return_node(&mut self, node: &ReturnNode<'pr>) {
        if node.arguments().is_some()
            && self.scope_blocks == 0
            && let Some(Some(name)) = self.defs.last()
        {
            let kw = node.keyword_loc();
            self.offenses.push(
                offense(
                    COP_NAME,
                    Severity::Warning,
                    format!("Do not return a value in `{}`.", name.text),
                    kw.start() as usize,
                    kw.end() as usize,
                    None,
                )
                .with_message_state(name.state(crate::rstring::State::FORMATTED_BINARY)),
            );
        }
        ruby_prism::visit_return_node(self, node);
    }
}
