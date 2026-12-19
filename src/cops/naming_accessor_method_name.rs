//! `Naming/AccessorMethodName`, matched on Prism's AST.
//!
//! Upstream (rubocop 1.92.3) `on_def`/`on_defs`: a method whose name does
//! not end in `!`, `?` or `=` and either starts with `get_` and has no
//! arguments (`!node.arguments?`), or starts with `set_` and has exactly one
//! argument that is an `arg` (`node.arguments.one? &&
//! node.first_argument.arg_type?`). The offense is `node.loc.name`, with
//! the reader message checked first. No correction.
//!
//! Parser to Prism, for this cop:
//!
//! * `def`/`defs` are both a `DefNode` (a receiver or not); `method_name`
//!   is the `DefNode`'s name and `loc.name` its `name_loc`.
//! * Parser's `args` children are the parameters of Prism's
//!   `ParametersNode`, one each: `arg` (`RequiredParameterNode`), `mlhs`
//!   (`MultiTargetNode`), `optarg`, `restarg`, post-rest `arg`s (`posts`),
//!   `kwarg`/`kwoptarg`, `kwrestarg`, `kwnilarg` (`**nil`), `forward_arg`
//!   (`...`, Prism's `ForwardingParameterNode` as `keyword_rest`) and
//!   `blockarg`. A def without parameters (or with an empty `()`) has no
//!   `ParametersNode`.
//! * So "no arguments" is no (or an empty) `ParametersNode`, and "one `arg`"
//!   is a single `RequiredParameterNode` in `requireds` with every other
//!   list and slot empty. A `MultiTargetNode` is `mlhs`, not `arg`.
//!
//! `AllCops: UseProjectIndex` sends the cop to the bridge (see
//! `docs/project-index.md`: with an index, upstream skips methods that
//! override an ancestor's); without an index upstream is file-local, which
//! is what runs here.

use super::util::offense;
use crate::config::value::Value;
use crate::config::{Config, CopConfig};
use crate::offense::{Offense, Severity};
use ruby_prism::{DefNode, ParametersNode};

pub const COP_NAME: &str = "Naming/AccessorMethodName";
const MSG_READER: &str = "Do not prefix reader method names with `get_`.";
const MSG_WRITER: &str = "Do not prefix writer method names with `set_`.";

pub const COP: super::Cop = super::Cop {
    native: Some(&AccessorMethodName),
    status: super::Status::Verified,
    notes: "0 diffs: spec corpus, 5 repos (own and default config), parameter-shape edge cases; UseProjectIndex goes to the bridge",
};

pub struct AccessorMethodName;

struct Cfg;

impl super::NativeCop for AccessorMethodName {
    fn name(&self) -> &'static str {
        COP_NAME
    }

    fn configure(
        &self,
        _cop_config: &CopConfig,
        config: &Config,
    ) -> Result<Box<dyn super::ConfiguredCop>, String> {
        // With the project index, upstream also skips overrides of methods
        // defined elsewhere (`overrides_inherited_method?`): leave that to
        // the bridge.
        if config
            .all_cops("UseProjectIndex")
            .is_some_and(Value::truthy)
        {
            return Err("AllCops: UseProjectIndex".into());
        }
        Ok(Box::new(Cfg))
    }
}

impl super::ConfiguredCop for Cfg {
    fn investigate(&self, file: &super::FileContext<'_>) -> Vec<Offense> {
        let mut v = Visitor { offenses: vec![] };
        for (_, node) in file.nodes().of(super::nodes::Kind::DefNode) {
            v.visit_def_node(&node.as_def_node().unwrap());
        }
        v.offenses
    }
}

struct Visitor {
    offenses: Vec<Offense>,
}

impl Visitor {
    fn visit_def_node(&mut self, node: &DefNode<'_>) {
        if let Some(message) = message(node) {
            let loc = node.name_loc();
            self.offenses.push(offense(
                COP_NAME,
                Severity::Convention,
                message.to_string(),
                loc.start() as usize,
                loc.end() as usize,
                None,
            ));
        }
    }
}

/// The offense message for `node`, if it has one (`proper_attribute_name?`,
/// then `bad_reader_name?` before `bad_writer_name?`).
fn message(node: &DefNode<'_>) -> Option<&'static str> {
    let name = node.name();
    let name = name.as_slice();
    if name.ends_with(b"!") || name.ends_with(b"?") || name.ends_with(b"=") {
        return None;
    }
    let params = node.parameters();
    if name.starts_with(b"get_") && params.as_ref().is_none_or(|p| arg_count(p) == 0) {
        Some(MSG_READER)
    } else if name.starts_with(b"set_")
        && params.as_ref().is_some_and(|p| {
            arg_count(p) == 1
                && p.requireds()
                    .iter()
                    .next()
                    .is_some_and(|r| r.as_required_parameter_node().is_some())
        })
    {
        Some(MSG_WRITER)
    } else {
        None
    }
}

/// The number of children of Parser's `args` node.
fn arg_count(p: &ParametersNode<'_>) -> usize {
    p.requireds().len()
        + p.optionals().len()
        + usize::from(p.rest().is_some())
        + p.posts().len()
        + p.keywords().len()
        + usize::from(p.keyword_rest().is_some())
        + usize::from(p.block().is_some())
}
