//! `Style/GlobalVars`, matched on Prism's AST.
//!
//! Upstream (rubocop 1.92.3) `on_gvar`/`on_gvasgn`: every global variable
//! read or assignment whose name is neither in `BUILT_IN_VARS` nor in
//! `AllowedVariables` is an offense at `node.loc.name`, without correction.
//!
//! Parser's node shapes map onto Prism's as follows:
//!
//! - `gvar` (a read, also inside `"#$foo"`, `defined?($foo)`, `^$foo`, and
//!   both names of `alias $a $b`) is a `GlobalVariableReadNode`; its name
//!   range is the whole node.
//! - `gvasgn` with a value (`$x = 1`) is a `GlobalVariableWriteNode`;
//!   `gvasgn` as the target of `op_asgn`/`or_asgn`/`and_asgn` (`$x += 1`,
//!   `$x ||= 1`, `$x &&= 1`) is a `GlobalVariable{Operator,Or,And}WriteNode`.
//!   The name range is Prism's `name_loc`. Parser has no `gvar` read there.
//! - `gvasgn` without a value (in `mlhs`, `rescue => $e`, `for $x in`) is a
//!   `GlobalVariableTargetNode`, whose whole range is the name.
//! - Parser's `nth_ref` (`$1`) and `back_ref` (`$&`, `` $` ``, `$'`, `$+`)
//!   are Prism's `NumberedReferenceReadNode` and `BackReferenceReadNode`:
//!   neither is a `gvar`, so neither is checked.
//!
//! Configuration: `AllowedVariables` is `map(&:to_sym)`ed, so an array of
//! strings or symbols works natively. Anything else (missing/`nil`, a
//! scalar, a hash, an array holding a non-string) makes upstream raise on the
//! first non-built-in global, and goes to the bridge.

use super::util::offense;
use crate::config::{Config, CopConfig, Value};
use crate::offense::{Offense, Severity};
use ruby_prism::{
    GlobalVariableAndWriteNode, GlobalVariableOperatorWriteNode, GlobalVariableOrWriteNode,
    GlobalVariableReadNode, GlobalVariableTargetNode, GlobalVariableWriteNode, Location, Visit,
};

pub const COP_NAME: &str = "Style/GlobalVars";
const MSG: &str = "Do not introduce global variables.";

pub const COP: super::Cop = super::Cop {
    native: Some(&GlobalVars),
    status: super::Status::Verified,
    notes: "0 diffs: spec corpus, corpus (own and default config), AllowedVariables as strings, symbols and nil (bridged), edge cases (op/or/and-assign, mlhs, rescue/for targets, interpolation, pin, alias)",
};

/// Built-in global variables and their English aliases (`BUILT_IN_VARS`).
const BUILT_IN_VARS: &[&str] = &[
    "$:",
    "$LOAD_PATH",
    "$\"",
    "$LOADED_FEATURES",
    "$0",
    "$PROGRAM_NAME",
    "$!",
    "$ERROR_INFO",
    "$@",
    "$ERROR_POSITION",
    "$;",
    "$FS",
    "$FIELD_SEPARATOR",
    "$,",
    "$OFS",
    "$OUTPUT_FIELD_SEPARATOR",
    "$/",
    "$RS",
    "$INPUT_RECORD_SEPARATOR",
    "$\\",
    "$ORS",
    "$OUTPUT_RECORD_SEPARATOR",
    "$.",
    "$NR",
    "$INPUT_LINE_NUMBER",
    "$_",
    "$LAST_READ_LINE",
    "$>",
    "$DEFAULT_OUTPUT",
    "$<",
    "$DEFAULT_INPUT",
    "$$",
    "$PID",
    "$PROCESS_ID",
    "$?",
    "$CHILD_STATUS",
    "$~",
    "$LAST_MATCH_INFO",
    "$=",
    "$IGNORECASE",
    "$*",
    "$ARGV",
    "$&",
    "$MATCH",
    "$`",
    "$PREMATCH",
    "$'",
    "$POSTMATCH",
    "$+",
    "$LAST_PAREN_MATCH",
    "$stdin",
    "$stdout",
    "$stderr",
    "$DEBUG",
    "$FILENAME",
    "$VERBOSE",
    "$SAFE",
    "$-0",
    "$-a",
    "$-d",
    "$-F",
    "$-i",
    "$-I",
    "$-l",
    "$-p",
    "$-v",
    "$-w",
    "$CLASSPATH",
    "$JRUBY_VERSION",
    "$JRUBY_REVISION",
    "$ENV_JAVA",
];

pub struct GlobalVars;

struct Cfg {
    user_vars: Vec<Vec<u8>>,
}

impl super::NativeCop for GlobalVars {
    fn name(&self) -> &'static str {
        COP_NAME
    }

    fn configure(
        &self,
        cop_config: &CopConfig,
        _config: &Config,
    ) -> Result<Box<dyn super::ConfiguredCop>, String> {
        let Some(Value::Array(items)) = cop_config.get("AllowedVariables") else {
            return Err("AllowedVariables is not an array".to_string());
        };
        let mut user_vars = Vec::with_capacity(items.len());
        for item in items.iter() {
            match item {
                Value::Str(s) | Value::Sym(s) => user_vars.push(s.as_bytes().to_vec()),
                _ => return Err("AllowedVariables holds a non-string".to_string()),
            }
        }
        Ok(Box::new(Cfg { user_vars }))
    }
}

impl super::ConfiguredCop for Cfg {
    fn investigate(&self, file: &super::FileContext<'_>) -> Vec<Offense> {
        let mut v = Visitor {
            cfg: self,
            offenses: vec![],
        };
        v.visit(&file.parse.node());
        v.offenses
    }
}

struct Visitor<'c> {
    cfg: &'c Cfg,
    offenses: Vec<Offense>,
}

impl Visitor<'_> {
    /// `check`: an offense at the name unless the variable is allowed.
    fn check(&mut self, name: &[u8], loc: Location<'_>) {
        let allowed = BUILT_IN_VARS.iter().any(|v| v.as_bytes() == name)
            || self.cfg.user_vars.iter().any(|v| v.as_slice() == name);
        if !allowed {
            self.offenses.push(offense(
                COP_NAME,
                Severity::Convention,
                MSG.to_string(),
                loc.start() as usize,
                loc.end() as usize,
                None,
            ));
        }
    }
}

impl<'pr> Visit<'pr> for Visitor<'_> {
    fn visit_global_variable_read_node(&mut self, node: &GlobalVariableReadNode<'pr>) {
        self.check(node.name().as_slice(), node.location());
    }

    fn visit_global_variable_target_node(&mut self, node: &GlobalVariableTargetNode<'pr>) {
        self.check(node.name().as_slice(), node.location());
    }

    fn visit_global_variable_write_node(&mut self, node: &GlobalVariableWriteNode<'pr>) {
        self.check(node.name().as_slice(), node.name_loc());
        ruby_prism::visit_global_variable_write_node(self, node);
    }

    fn visit_global_variable_operator_write_node(
        &mut self,
        node: &GlobalVariableOperatorWriteNode<'pr>,
    ) {
        self.check(node.name().as_slice(), node.name_loc());
        ruby_prism::visit_global_variable_operator_write_node(self, node);
    }

    fn visit_global_variable_or_write_node(&mut self, node: &GlobalVariableOrWriteNode<'pr>) {
        self.check(node.name().as_slice(), node.name_loc());
        ruby_prism::visit_global_variable_or_write_node(self, node);
    }

    fn visit_global_variable_and_write_node(&mut self, node: &GlobalVariableAndWriteNode<'pr>) {
        self.check(node.name().as_slice(), node.name_loc());
        ruby_prism::visit_global_variable_and_write_node(self, node);
    }
}
