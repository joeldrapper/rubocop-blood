//! `Lint/StructNewOverride`, matched on Prism's AST.
//!
//! Upstream (rubocop 1.92.3) checks every Parser `send` (not `csend`) of
//! `new` on `Struct`/`::Struct` (`(const {nil? cbase} :Struct)`). Each
//! argument that is a `sym` or `str` (but not a `str` in first position, the
//! class name) whose value is one of `Struct`'s instance methods gets an
//! offense at the argument, with the value's `inspect` in the message.
//!
//! Parser shapes over Prism:
//!
//! * The `send` is a non-safe-navigation `CallNode` named `new`; no other
//!   Prism node builds a Parser `send` of `new` on a constant.
//! * Parser's arguments are Prism's plus a block-pass, which is last and
//!   neither `sym` nor `str`, so Prism's arguments suffice (indices agree).
//! * A `sym` is a `SymbolNode`, a `str` a `StringNode` (`?a` included);
//!   interpolated or adjacent literals are `dsym`/`dstr` in both. A string or
//!   symbol whose content holds a newline is a `dstr`/`dsym` in Parser but a
//!   plain node in Prism; its value then holds a newline, which no method
//!   name has, so it is never reported either way (and a `dstr` in first
//!   position is skipped as not being a member name, as a `str` is). A line
//!   continuation stays a `str` in Parser, as in Prism. `__FILE__` (a Parser
//!   `str`) holds the absolute path, never a method name.
//! * Values compare as bytes (`unescaped`). Every listed name inspects as
//!   itself after `:` (symbols) or between `"` (strings).

use super::util::{is_global_const, offense};
use crate::config::{Config, CopConfig};
use crate::offense::{Offense, Severity};
use ruby_prism::{CallNode, Visit};

pub const COP_NAME: &str = "Lint/StructNewOverride";

pub const COP: super::Cop = super::Cop {
    status: super::Status::Verified,
    native: Some(&StructNewOverride),
    notes: "0 diffs: spec corpus, corpus (default config), edge cases",
};

/// `STRUCT_METHOD_NAMES`: `Struct.instance_methods.sort` in Ruby 4.0.0.
const STRUCT_METHOD_NAMES: &str = "\
    ! != !~ <=> == === [] []= __id__ __send__ all? any? chain chunk chunk_while class clone \
    collect collect_concat compact count cycle deconstruct deconstruct_keys \
    define_singleton_method detect dig display drop drop_while dup each each_cons each_entry \
    each_pair each_slice each_with_index each_with_object entries enum_for eql? equal? extend \
    filter filter_map find find_all find_index first flat_map freeze frozen? grep grep_v \
    group_by hash include? inject inspect instance_eval instance_exec instance_of? \
    instance_variable_defined? instance_variable_get instance_variable_set instance_variables \
    is_a? itself kind_of? lazy length map max max_by member? members method methods \
    min min_by minmax minmax_by nil? none? object_id one? partition private_methods \
    protected_methods public_method public_methods public_send reduce reject \
    remove_instance_variable respond_to? reverse_each select send singleton_class \
    singleton_method singleton_methods size slice_after slice_before slice_when sort sort_by \
    sum take take_while tally tap then to_a to_enum to_h to_s to_set uniq values values_at \
    yield_self zip";

fn struct_method(name: &[u8]) -> bool {
    STRUCT_METHOD_NAMES
        .split_ascii_whitespace()
        .any(|m| m.as_bytes() == name)
}

pub struct StructNewOverride;

pub struct Cfg;

impl super::NativeCop for StructNewOverride {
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
        let mut w = Walker { offenses: vec![] };
        w.visit(&file.parse.node());
        w.offenses
    }
}

struct Walker {
    offenses: Vec<Offense>,
}

impl Walker {
    fn check(&mut self, node: &CallNode<'_>) {
        if node.is_safe_navigation() || node.name().as_slice() != b"new" {
            return;
        }
        if !node
            .receiver()
            .is_some_and(|r| is_global_const(&r, &[b"Struct"]))
        {
            return;
        }
        let Some(args) = node.arguments() else {
            return;
        };
        for (index, arg) in args.arguments().iter().enumerate() {
            let (value, quote_open, quote_close) = if let Some(s) = arg.as_symbol_node() {
                (s.unescaped().to_vec(), ":", "")
            } else if let Some(s) = arg.as_string_node() {
                // The first `str` is the class name.
                if index == 0 {
                    continue;
                }
                (s.unescaped().to_vec(), "\"", "\"")
            } else {
                continue;
            };
            if !struct_method(&value) {
                continue;
            }
            // Listed names are ASCII.
            let name = String::from_utf8_lossy(&value);
            let loc = arg.location();
            self.offenses.push(offense(
                COP_NAME,
                Severity::Warning,
                format!(
                    "`{quote_open}{name}{quote_close}` member overrides `Struct#{name}` \
                     and it may be unexpected."
                ),
                loc.start() as usize,
                loc.end() as usize,
                None,
            ));
        }
    }
}

impl<'pr> Visit<'pr> for Walker {
    fn visit_call_node(&mut self, node: &CallNode<'pr>) {
        self.check(node);
        ruby_prism::visit_call_node(self, node);
    }
}
