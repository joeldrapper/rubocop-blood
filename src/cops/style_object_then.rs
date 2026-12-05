//! `Style/ObjectThen`, matched directly on Prism's AST.
//!
//! Upstream (rubocop 1.92.3) checks `then`/`yield_self` calls from
//! `on_block` (and its `numblock`/`itblock` aliases) and from `on_send`
//! (and `on_csend`) when the only argument is a block pass. A call whose
//! method is not the `EnforcedStyle` is reported at its selector, which is
//! replaced with the style's method name, a Symbol (`self.then`, a String,
//! for a receiverless `yield_self` under `then`). `minimum_target_ruby_version 2.6` is applied
//! by the runner.
//!
//! Parser-vs-Prism mapping:
//!
//! * `on_block`: a Parser `block`/`numblock`/`itblock` whose `send_node` is
//!   a `send`/`csend` is a `CallNode` carrying a `BlockNode`, whatever its
//!   parameters. Blocks on `super`/`zsuper` and `->` lambdas have the
//!   method names `super`/`lambda`, never `then`/`yield_self`.
//! * `on_send`: Parser's `&blk` is an argument, Prism's a
//!   `BlockArgumentNode` in `block`; `node.arguments.one? &&
//!   node.first_argument.block_pass_type?` is a call with no
//!   `ArgumentsNode` and a `BlockArgumentNode` (anonymous `&` included).
//!   A call with a literal block has no block pass, so the two callbacks
//!   never report the same call.
//! * `node.loc.selector` is the `CallNode`'s `message_loc`.

use crate::config::Value;
use crate::offense::{Edit, Offense, Severity};
use ruby_prism::{CallNode, Node, Visit};

use super::util::literal_block;

pub const COP_NAME: &str = "Style/ObjectThen";

/// This cop's entry ([`super::Cop`]).
pub const COP: super::Cop = super::Cop {
    status: super::Status::Verified,
    native: Some(&ObjectThen),
    notes: "0 diffs: spec corpus, 5 repos (default + src), both EnforcedStyles at TargetRubyVersion 2.5/2.6/2.7/3.4 on rails/discourse/mastodon + edge set (CRLF, BOM, multibyte, &., numblock/itblock, ::, anonymous &); -a/-A 0 diffs on spec corpus, rails/mastodon/sinatra/discourse and edge set in both styles",
};

/// The native-cop hook ([`super::NativeCop`]).
pub struct ObjectThen;

/// `ConfigurableEnforcedStyle#style`.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum EnforcedStyle {
    Then,
    YieldSelf,
}

impl EnforcedStyle {
    fn method(self) -> &'static str {
        match self {
            EnforcedStyle::Then => "then",
            EnforcedStyle::YieldSelf => "yield_self",
        }
    }
}

#[derive(Debug, Clone, Copy)]
pub struct Config {
    pub style: EnforcedStyle,
}

impl super::NativeCop for ObjectThen {
    fn name(&self) -> &'static str {
        COP_NAME
    }

    fn configure(
        &self,
        cop_config: &crate::config::CopConfig,
        _config: &crate::config::Config,
    ) -> Result<Box<dyn super::ConfiguredCop>, String> {
        // `ConfigurableEnforcedStyle#style`: `EnforcedStyle.to_sym`, which
        // must be one of `SupportedStyles` (upstream raises otherwise, so
        // the bridge reproduces it).
        let sym = |v: &Value| match v {
            Value::Str(s) | Value::Sym(s) => Some(s.clone()),
            _ => None,
        };
        let style = cop_config
            .get("EnforcedStyle")
            .and_then(sym)
            .ok_or("EnforcedStyle is not a string")?;
        let supported = cop_config
            .get("SupportedStyles")
            .and_then(|v| match v {
                // Upstream's `map(&:to_sym)` raises on any non-string entry.
                Value::Array(a) => a.iter().map(sym).collect::<Option<Vec<_>>>(),
                _ => None,
            })
            .ok_or("SupportedStyles is not an array of strings")?;
        if !supported.contains(&style) {
            return Err(format!("unsupported EnforcedStyle {style}"));
        }
        let style = match style.as_str() {
            "then" => EnforcedStyle::Then,
            "yield_self" => EnforcedStyle::YieldSelf,
            _ => return Err(format!("unsupported EnforcedStyle {style}")),
        };
        // `Severity` and `AutoCorrect` are applied by the runner.
        Ok(Box::new(Config { style }))
    }

    fn native_autocorrect(&self) -> bool {
        true
    }
}

impl super::ConfiguredCop for Config {
    fn investigate(&self, file: &super::FileContext<'_>) -> Vec<Offense> {
        let mut offenses = check(&file.parse.node(), self);
        // `prefer` is the `style` Symbol, except the String `'self.then'`:
        // a Symbol replacement (see `Corrector::replace_symbol`).
        let len = file.source.raw.len();
        for o in &mut offenses {
            o.corrector =
                super::util::symbol_corrector(len, &o.edits, |e| e.replacement != b"self.then");
        }
        offenses
    }
}

/// Runs the cop over one parsed file.
pub fn check(root: &Node<'_>, cfg: &Config) -> Vec<Offense> {
    let mut v = Checker {
        cfg,
        offenses: vec![],
    };
    v.visit(root);
    v.offenses
}

struct Checker<'a> {
    cfg: &'a Config,
    offenses: Vec<Offense>,
}

impl<'pr> Visit<'pr> for Checker<'_> {
    fn visit_call_node(&mut self, node: &CallNode<'pr>) {
        self.on_call(node);
        ruby_prism::visit_call_node(self, node);
    }
}

impl Checker<'_> {
    /// `on_block` (a call with a literal block) and `on_send`/`on_csend`
    /// (a call whose only Parser argument is a block pass), restricted to
    /// `RESTRICT_ON_SEND`.
    fn on_call(&mut self, node: &CallNode<'_>) {
        let name = node.name();
        let name = name.as_slice();
        if name != b"then" && name != b"yield_self" {
            return;
        }
        let block_pass_only = node.arguments().is_none()
            && node
                .block()
                .is_some_and(|b| b.as_block_argument_node().is_some());
        if literal_block(node).is_some() || block_pass_only {
            self.check_method_node(node, name);
        }
    }

    /// `check_method_node`. `correct_style_detected` /
    /// `opposite_style_detected` only feed `--auto-gen-config`.
    fn check_method_node(&mut self, node: &CallNode<'_>, name: &[u8]) {
        let style = self.cfg.style.method();
        // `preferred_method?`: `node.method?(style)`.
        if name == style.as_bytes() {
            return;
        }
        let Some(selector) = node.message_loc() else {
            return;
        };
        let (begin, end) = (selector.start() as usize, selector.end() as usize);
        // `style == :then && node.receiver.nil? ? 'self.then' : style`.
        let prefer = if self.cfg.style == EnforcedStyle::Then && node.receiver().is_none() {
            "self.then"
        } else {
            style
        };
        self.offenses.push(Offense {
            cop_name: COP_NAME.to_string(),
            severity: Severity::Convention,
            // `message`: `Prefer `%<prefer>s` over `%<current>s`.`
            message: format!("Prefer `{style}` over `{}`.", String::from_utf8_lossy(name)),
            begin,
            end,
            correctable: true,
            edits: vec![Edit {
                begin,
                end,
                replacement: prefer.as_bytes().to_vec(),
                replacement_json: None,
            }],
            ..Default::default()
        });
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    /// `(offense text, message, corrected source)` of each offense.
    fn run(src: &str, style: EnforcedStyle) -> Vec<(String, String, String)> {
        let result = ruby_prism::parse(src.as_bytes());
        assert!(result.errors().next().is_none(), "syntax error in {src:?}");
        let mut offs = check(&result.node(), &Config { style });
        offs.sort_by_key(|o| o.begin);
        offs.iter()
            .map(|o| {
                let mut out = src.as_bytes().to_vec();
                for e in o.edits.iter().rev() {
                    out.splice(e.begin..e.end, e.replacement.iter().copied());
                }
                (
                    src[o.begin..o.end].to_string(),
                    o.message.clone(),
                    String::from_utf8(out).unwrap(),
                )
            })
            .collect()
    }

    fn one(src: &str, style: EnforcedStyle) -> String {
        let r = run(src, style);
        assert_eq!(r.len(), 1, "{src:?}: {r:?}");
        r[0].2.clone()
    }

    #[test]
    fn then_style() {
        use EnforcedStyle::Then as T;
        assert_eq!(
            run("obj.yield_self { |e| e.test }\n", T)[0].1,
            "Prefer `then` over `yield_self`."
        );
        assert_eq!(one("obj&.yield_self { _1 }\n", T), "obj&.then { _1 }\n");
        assert_eq!(one("obj.yield_self { it }\n", T), "obj.then { it }\n");
        assert_eq!(one("obj.yield_self(&:t)\n", T), "obj.then(&:t)\n");
        assert_eq!(one("obj&.yield_self(&:t)\n", T), "obj&.then(&:t)\n");
        assert_eq!(one("yield_self { |o| o }\n", T), "self.then { |o| o }\n");
        assert_eq!(one("yield_self(&:t)\n", T), "self.then(&:t)\n");
        assert_eq!(one("obj.yield_self(1) { }\n", T), "obj.then(1) { }\n");
        assert!(
            run(
                "obj.then { }\nobj.yield_self\nobj.yield_self(o, &:t)\nobj.map { }\n",
                T
            )
            .is_empty()
        );
    }

    #[test]
    fn yield_self_style() {
        use EnforcedStyle::YieldSelf as Y;
        assert_eq!(
            run("obj.then { |e| e.test }\n", Y)[0].1,
            "Prefer `yield_self` over `then`."
        );
        assert_eq!(one("obj&.then(&:t)\n", Y), "obj&.yield_self(&:t)\n");
        assert_eq!(one("self.then do end\n", Y), "self.yield_self do end\n");
        assert!(run("obj.yield_self { }\nobj.then\nobj&.then(o, &:t)\n", Y).is_empty());
    }
}
