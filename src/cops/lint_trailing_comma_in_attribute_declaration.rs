//! `Lint/TrailingCommaInAttributeDeclaration`, matched on Prism's AST.
//!
//! Upstream (rubocop 1.92.3) looks at every `attr_reader`/`attr_writer`/
//! `attr_accessor`/`attr` send without a receiver (`attribute_accessor?`)
//! whose last argument is a `def`/`defs` and which has more than one
//! argument. The offense is the single character found by
//! `range_with_surrounding_space(arguments[-2], side: :right).end.resize(1)`
//! (normally the comma), and the correction removes it. Parser-vs-Prism
//! mapping:
//!
//! * `(send nil? {:attr_reader ...} ...)` = a Prism CallNode with no
//!   receiver and one of those names. Parser's `send` with a nil receiver
//!   is never a `csend`, and upstream has no `on_csend`.
//! * `def`/`defs` (`any_def_type?`) = Prism's DefNode (with or without a
//!   receiver). A parenthesized `(def x; end)` is a Parser `begin` /
//!   Prism ParenthesesNode and does not count.
//! * Parser's arguments include a block-pass, but a `&blk` would be the last
//!   argument and so never a `def`: when the last argument is a DefNode,
//!   Prism's `arguments()` list is exactly Parser's arguments.
//! * `range_with_surrounding_space(side: :right)` with the defaults skips
//!   `[ \t]*`, then `\n*` (no continuations, no other whitespace), on
//!   `buffer.source`, which turns `\r\n` into `\n`; on the raw bytes a
//!   `\r\n` counts as one newline. `resize(1)` takes one character there,
//!   whatever it is (a space after the newlines, or a `#` in
//!   `attr_reader(:a # c` + newline + `, def x; end)`), as upstream does.

use super::util::offense;
use crate::config::{Config, CopConfig};
use crate::offense::{Edit, Offense, Severity};
use ruby_prism::{CallNode, Visit};

pub const COP_NAME: &str = "Lint/TrailingCommaInAttributeDeclaration";

pub const COP: super::Cop = super::Cop {
    status: super::Status::Verified,
    native: Some(&TrailingCommaInAttributeDeclaration),
    notes: "0 diffs: upstream spec corpus, rails/mastodon/discourse/sinatra/rubocop-rspec (own and default config), \
            CRLF, `\\` continuation, multibyte and nested-def edge cases; autocorrect -a/-A on repos and specs (no options)",
};

const MSG: &str = "Avoid leaving a trailing comma in attribute declarations.";

const ATTRIBUTE_METHODS: &[&[u8]] = &[b"attr_reader", b"attr_writer", b"attr_accessor", b"attr"];

pub struct TrailingCommaInAttributeDeclaration;

pub struct Cfg;

impl super::NativeCop for TrailingCommaInAttributeDeclaration {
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

    fn native_autocorrect(&self) -> bool {
        true
    }
}

impl super::ConfiguredCop for Cfg {
    fn investigate(&self, file: &super::FileContext<'_>) -> Vec<Offense> {
        let mut w = Walker {
            src: &file.source.raw,
            offenses: vec![],
        };
        w.visit(&file.parse.node());
        w.offenses
    }
}

struct Walker<'a> {
    src: &'a [u8],
    offenses: Vec<Offense>,
}

impl Walker<'_> {
    fn on_send(&mut self, call: &CallNode<'_>) {
        if call.receiver().is_some() || !ATTRIBUTE_METHODS.contains(&call.name().as_slice()) {
            return;
        }
        let Some(args) = call.arguments() else {
            return;
        };
        let args: Vec<_> = args.arguments().iter().collect();
        if args.len() < 2 || args.last().and_then(|a| a.as_def_node()).is_none() {
            return;
        }
        let begin = self.trailing_comma_pos(args[args.len() - 2].location().end() as usize);
        let end = (begin + char_len(self.src, begin)).min(self.src.len());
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
            MSG.to_string(),
            begin,
            end,
            Some(vec![Edit {
                begin,
                end,
                replacement: Vec::new(),
                replacement_json: None,
            }]),
        ));
    }

    /// `range_with_surrounding_space(range, side: :right).end_pos`: skip
    /// spaces and tabs, then newlines (`\r\n` being one in Parser's buffer).
    fn trailing_comma_pos(&self, mut pos: usize) -> usize {
        let src = self.src;
        while pos < src.len() && matches!(src[pos], b' ' | b'\t') {
            pos += 1;
        }
        loop {
            if src.get(pos) == Some(&b'\n') {
                pos += 1;
            } else if src.get(pos) == Some(&b'\r') && src.get(pos + 1) == Some(&b'\n') {
                pos += 2;
            } else {
                break;
            }
        }
        pos
    }
}

/// The byte length of the (UTF-8) character starting at `pos`.
fn char_len(src: &[u8], pos: usize) -> usize {
    match src.get(pos) {
        None => 1,
        Some(&b) if b < 0x80 => 1,
        Some(&b) if b >= 0xF0 => 4,
        Some(&b) if b >= 0xE0 => 3,
        Some(&b) if b >= 0xC0 => 2,
        Some(_) => 1,
    }
}

impl<'pr> Visit<'pr> for Walker<'_> {
    fn visit_call_node(&mut self, node: &CallNode<'pr>) {
        self.on_send(node);
        ruby_prism::visit_call_node(self, node);
    }
}
