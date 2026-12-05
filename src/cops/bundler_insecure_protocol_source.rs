//! `Bundler/InsecureProtocolSource`, matched on Prism's AST.
//!
//! Upstream (rubocop 1.92.3) matches, in `on_send` only (`RESTRICT_ON_SEND`
//! `source`, no `csend` alias, which a receiverless call never is anyway):
//!
//! ```text
//! (send nil? :source
//!   ${(sym :gemcutter) (sym :rubygems) (sym :rubyforge) (:str "http://rubygems.org")})
//! ```
//!
//! A symbol is reported as ``The source `:<name>` is deprecated ...``; the
//! string as ``Use `https://rubygems.org` instead of `http://rubygems.org`.``,
//! unless `AllowHttpProtocol` (`cop_config.fetch('AllowHttpProtocol', true)`,
//! Ruby truthiness) is set. The offense is the argument's whole range, and
//! the correction replaces it with `'https://rubygems.org'`.
//!
//! Parser shapes over Prism:
//!
//! * The `send` is a receiverless `CallNode` named `source`; a literal block
//!   does not matter (Parser's `block` wraps the `send`). Its Parser
//!   arguments are Prism's plus a `&blk` block argument, and the pattern
//!   takes exactly one.
//! * `(sym :x)` is a Prism `SymbolNode` whose unescaped value is `x`
//!   (`:"rubygems"`, `%s(rubygems)` and escapes included); an interpolated
//!   symbol is a Parser `dsym`.
//! * `(str "http://rubygems.org")` is a Prism `StringNode` with that
//!   unescaped value. Parser gives such a value a `str` even with a
//!   backslash line continuation; adjacent literals (`'a' 'b'`) and
//!   interpolation are `dstr`, and a heredoc's value ends in a newline.

use super::util::offense;
use crate::config::{Config, CopConfig};
use crate::offense::{Edit, Offense, Severity};
use ruby_prism::{CallNode, Node, Visit};

pub const COP_NAME: &str = "Bundler/InsecureProtocolSource";

pub const COP: super::Cop = super::Cop {
    status: super::Status::Verified,
    native: Some(&InsecureProtocolSource),
    notes: "0 diffs: spec corpus, 10 corpus variants, difftest, -a/-A (difftest + spec mini corpus + \
            fixtures), fixtures for AllowHttpProtocol true/false/nil/0/'no', Include \
            (Gemfile/gems.rb/*.gemfile/override), TargetRubyVersion 2.6/3.4, sym spellings \
            (:\"x\", %s, escapes, dsym), str spellings (dq/%q/escapes/continuation/dstr/heredoc), \
            block/&blk/extra args/splat/receiver/csend, directives, CRLF, non-UTF-8/magic encoding",
};

const MSG_HTTP_PROTOCOL: &str = "Use `https://rubygems.org` instead of `http://rubygems.org`.";
const HTTP_SOURCE: &[u8] = b"http://rubygems.org";
const REPLACEMENT: &[u8] = b"'https://rubygems.org'";

pub struct InsecureProtocolSource;

struct Cfg {
    allow_http_protocol: bool,
}

impl super::NativeCop for InsecureProtocolSource {
    fn name(&self) -> &'static str {
        COP_NAME
    }

    fn configure(
        &self,
        cop_config: &CopConfig,
        _config: &Config,
    ) -> Result<Box<dyn super::ConfiguredCop>, String> {
        let allow_http_protocol = cop_config
            .get("AllowHttpProtocol")
            .is_none_or(|v| v.truthy());
        Ok(Box::new(Cfg {
            allow_http_protocol,
        }))
    }

    fn native_autocorrect(&self) -> bool {
        true
    }
}

impl super::ConfiguredCop for Cfg {
    fn investigate(&self, file: &super::FileContext<'_>) -> Vec<Offense> {
        let mut w = Walker {
            cfg: self,
            offenses: vec![],
        };
        w.visit(&file.parse.node());
        w.offenses
    }
}

struct Walker<'c> {
    cfg: &'c Cfg,
    offenses: Vec<Offense>,
}

/// The single Parser argument of `call`, if it has exactly one.
fn single_parser_arg<'pr>(call: &CallNode<'pr>) -> Option<Node<'pr>> {
    let mut args: Vec<Node<'pr>> = call
        .arguments()
        .map(|a| a.arguments().iter().collect())
        .unwrap_or_default();
    args.extend(
        call.block()
            .filter(|b| b.as_block_argument_node().is_some()),
    );
    if args.len() == 1 { args.pop() } else { None }
}

impl Walker<'_> {
    fn check(&mut self, call: &CallNode<'_>) {
        if call.receiver().is_some() || call.name().as_slice() != b"source" {
            return;
        }
        let Some(arg) = single_parser_arg(call) else {
            return;
        };
        let message = if let Some(sym) = arg.as_symbol_node() {
            let value = sym.unescaped();
            if !matches!(value, b"gemcutter" | b"rubygems" | b"rubyforge") {
                return;
            }
            format!(
                "The source `:{}` is deprecated because HTTP requests are insecure. \
                 Please change your source to 'https://rubygems.org' if possible, \
                 or 'http://rubygems.org' if not.",
                String::from_utf8_lossy(value)
            )
        } else if let Some(s) = arg.as_string_node() {
            if s.unescaped() != HTTP_SOURCE || self.cfg.allow_http_protocol {
                return;
            }
            MSG_HTTP_PROTOCOL.to_string()
        } else {
            return;
        };
        let loc = arg.location();
        let (begin, end) = (loc.start() as usize, loc.end() as usize);
        self.offenses.push(offense(
            COP_NAME,
            Severity::Convention,
            message,
            begin,
            end,
            Some(vec![Edit {
                begin,
                end,
                replacement: REPLACEMENT.to_vec(),
                replacement_json: None,
            }]),
        ));
    }
}

impl<'pr> Visit<'pr> for Walker<'_> {
    fn visit_call_node(&mut self, node: &CallNode<'pr>) {
        self.check(node);
        ruby_prism::visit_call_node(self, node);
    }
}
