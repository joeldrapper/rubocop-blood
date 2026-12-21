//! `Layout/SpaceInsideReferenceBrackets` (rubocop 1.92.3).
//!
//! Upstream's `on_send` for `[]`/`[]=` (no `on_csend`). rubocop-ast does not
//! emit `index`/`indexasgn`, so every Parser node that is a `send` of `[]`
//! or `[]=` is checked; in Prism those are:
//!
//! - a `CallNode` named `[]`/`[]=` without `&.` (`a[1]`, `a[1] = 2`, and the
//!   dotted `a.[](1)`, whose `[]` is a `tAREF` token, so never matches);
//! - the receiver-to-`]` part of `IndexOperatorWriteNode`,
//!   `IndexOrWriteNode`, `IndexAndWriteNode` (`a[1] += 2`: Parser's
//!   `(op_asgn (send a :[] 1) ...)`);
//! - `IndexTargetNode` (`a[1], b = ...`, `for`, `rescue =>`: `send :[]=`).
//!
//! The node's range is Parser's `send` expression: a `CallNode` with a
//! literal block (`x[1] { }`) ends before the block.
//!
//! Everything else is the shared [`SurroundingSpace`] mixin, token for token
//! as upstream (`tokens_within` the node, the `tLBRACK2` at the selector,
//! bracket counting to the closing `]`).

use super::FileContext;
use super::mixins::surrounding_space::{
    SurroundingSpace, add_space, empty_brackets, empty_corrections, index_of, remove_space,
};
use super::nodes::Kind;
use crate::config::{Config, CopConfig};
use crate::offense::{Offense, Severity};
use crate::tokens::Token;
use ruby_prism::{CallNode, Location, Node};

#[allow(clippy::needless_update)] // keeps fields added to `Cop` later at their defaults
pub const COP: super::Cop = super::Cop {
    native: Some(&SpaceInsideReferenceBrackets),
    status: super::Status::Verified,
    notes: "Built on the shared `SurroundingSpace` mixin (`src/cops/mixins`); \
            all four style combinations and native autocorrect (-a/-A) diffed clean.",
    ..super::Cop::BRIDGE
};

pub const COP_NAME: &str = "Layout/SpaceInsideReferenceBrackets";
const MSG: &str = "%<command>s space inside reference brackets.";
const EMPTY_MSG: &str = "%<command>s space inside empty reference brackets.";

/// The native-cop hook.
pub struct SpaceInsideReferenceBrackets;

#[derive(Debug, Clone, Default)]
pub struct Cfg {
    /// `EnforcedStyle: no_space` (otherwise `space`).
    pub no_space: bool,
    /// `cop_config['EnforcedStyleForEmptyBrackets']` (compared with strings).
    pub empty_config: Option<String>,
}

impl super::NativeCop for SpaceInsideReferenceBrackets {
    fn name(&self) -> &'static str {
        COP_NAME
    }

    fn native_autocorrect(&self) -> bool {
        true
    }

    fn configure(
        &self,
        cop_config: &CopConfig,
        _config: &Config,
    ) -> Result<Box<dyn super::ConfiguredCop>, String> {
        // `ConfigurableEnforcedStyle#style`: raises for a style missing from
        // `SupportedStyles`; the bridge reproduces that.
        let style = cop_config.get("EnforcedStyle").map(|v| v.to_s());
        let supported = cop_config.strings("SupportedStyles");
        let no_space = match style.as_deref() {
            Some(s @ ("space" | "no_space")) if supported.iter().any(|x| x == s) => s == "no_space",
            other => return Err(format!("unsupported EnforcedStyle {other:?}")),
        };
        Ok(Box::new(Cfg {
            no_space,
            empty_config: cop_config
                .str("EnforcedStyleForEmptyBrackets")
                .map(str::to_string),
        }))
    }
}

impl super::ConfiguredCop for Cfg {
    fn investigate(&self, file: &FileContext<'_>) -> Vec<Offense> {
        let mut v = Checker {
            file,
            cfg: self,
            ss: SurroundingSpace::new(file, COP_NAME, Severity::Convention),
        };
        let nodes = file.nodes();
        for id in nodes.ids_of_any(&[
            Kind::CallNode,
            Kind::IndexOperatorWriteNode,
            Kind::IndexOrWriteNode,
            Kind::IndexAndWriteNode,
            Kind::IndexTargetNode,
        ]) {
            v.visit(nodes.node(id));
        }
        v.ss.offenses
    }
}

struct Checker<'a, 'c> {
    file: &'a FileContext<'c>,
    cfg: &'a Cfg,
    ss: SurroundingSpace<'a, 'c, (usize, usize)>,
}

impl Checker<'_, '_> {
    /// `on_send` for a `[]`/`[]=` send spanning `begin..end` whose selector
    /// begins at `selector`.
    fn on_send(&mut self, begin: usize, end: usize, selector: usize) {
        let file = self.file;
        let tokens: Vec<&Token> = file.tokens().within(begin, end).collect();
        // left_ref_bracket
        let Some(left) = tokens
            .iter()
            .copied()
            .find(|t| t.left_ref_bracket() && t.begin == selector)
        else {
            return;
        };
        // closing_bracket: the `]` always lies within the node, as the
        // node ends at or after it.
        let Some(right) = closing_bracket(&tokens, left) else {
            return;
        };
        let src: &[u8] = &file.source.raw;
        let empty_config = self.cfg.empty_config.as_deref();
        let no_space = self.cfg.no_space;
        let autocorrect = |c: &mut crate::corrector::Corrector| {
            if empty_brackets(&tokens, left, right) {
                empty_corrections(src, c, empty_config, left, right)
            } else if no_space {
                remove_space(src, c, left, right)
            } else {
                add_space(src, c, left, right)
            }
        };
        let node = (begin, end);
        // An `Err` is a `ClobberingError` upstream's corrector would raise;
        // these edits never overlap.
        if empty_brackets(&tokens, left, right) {
            let _ = self
                .ss
                .empty_offenses(left, right, EMPTY_MSG, empty_config, &autocorrect);
            return;
        }
        let index = file.source.line_index();
        // node.multiline?
        if index.line_of(begin) != index.line_of(end) {
            return;
        }
        let _ = if no_space {
            self.ss.no_space_offenses(
                node,
                Some(left),
                Some(right),
                MSG,
                false,
                false,
                &autocorrect,
            )
        } else {
            self.ss.space_offenses(
                node,
                Some(left),
                Some(right),
                MSG,
                false,
                false,
                &autocorrect,
            )
        };
    }

    /// The index part (`recv[args]`) of an index op-assignment or target.
    fn on_index(
        &mut self,
        receiver: Option<ruby_prism::Node<'_>>,
        call_operator: Option<Location<'_>>,
        opening: Location<'_>,
        closing: Location<'_>,
    ) {
        if call_operator.is_some_and(|l| l.as_slice() == b"&.") {
            return;
        }
        let begin = receiver.map_or(opening.start(), |r| r.location().start()) as usize;
        self.on_send(begin, closing.end() as usize, opening.start() as usize);
    }
}

/// `closing_bracket(tokens, opening_bracket)`.
fn closing_bracket<'t>(tokens: &[&'t Token], opening: &Token) -> Option<&'t Token> {
    let i = index_of(tokens, opening)?;
    let mut depth = 0i64;
    for &t in &tokens[i..] {
        if t.left_bracket() {
            depth += 1;
        }
        if t.right_bracket() {
            depth -= 1;
            if depth == 0 {
                return Some(t);
            }
        }
    }
    None
}

/// Parser's `send` expression of a call: without a literal block.
fn send_end(call: &CallNode<'_>) -> usize {
    if call.block().is_some_and(|b| b.as_block_node().is_some()) {
        [
            call.closing_loc().map(|l| l.end()),
            call.arguments().map(|a| a.location().end()),
            call.message_loc().map(|l| l.end()),
            call.receiver().map(|r| r.location().end()),
        ]
        .into_iter()
        .flatten()
        .max()
        .unwrap_or(call.location().end()) as usize
    } else {
        call.location().end() as usize
    }
}

impl Checker<'_, '_> {
    /// What the old visitor did for each node before recursing (the walk
    /// itself is the shared one).
    fn visit(&mut self, node: &Node<'_>) {
        if let Some(node) = node.as_call_node() {
            let name = node.name().as_slice();
            if (name == b"[]" || name == b"[]=")
                && !node.is_safe_navigation()
                && let Some(selector) = node.message_loc()
            {
                self.on_send(
                    node.location().start() as usize,
                    send_end(&node),
                    selector.start() as usize,
                );
            }
        } else if let Some(node) = node.as_index_operator_write_node() {
            self.on_index(
                node.receiver(),
                node.call_operator_loc(),
                node.opening_loc(),
                node.closing_loc(),
            );
        } else if let Some(node) = node.as_index_or_write_node() {
            self.on_index(
                node.receiver(),
                node.call_operator_loc(),
                node.opening_loc(),
                node.closing_loc(),
            );
        } else if let Some(node) = node.as_index_and_write_node() {
            self.on_index(
                node.receiver(),
                node.call_operator_loc(),
                node.opening_loc(),
                node.closing_loc(),
            );
        } else if let Some(node) = node.as_index_target_node() {
            self.on_index(
                Some(node.receiver()),
                None,
                node.opening_loc(),
                node.closing_loc(),
            );
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::config::{ConfigOptions, ConfigStore};
    use crate::cops::NativeCop;
    use crate::source::SourceFile;

    /// (line, 1-based column, length, message) per offense, and the source
    /// with every correction applied.
    fn run(src: &str, options: &str) -> (Vec<(usize, usize, usize, String)>, String) {
        let dir = std::env::temp_dir().join(format!(
            "rubocop-native-sirb-{}-{}",
            std::process::id(),
            src.len() ^ (options.len() << 16)
        ));
        std::fs::create_dir_all(&dir).unwrap();
        std::fs::write(
            dir.join(".rubocop.yml"),
            format!("AllCops:\n  TargetRubyVersion: 3.4\n{COP_NAME}:\n  Enabled: true\n{options}"),
        )
        .unwrap();
        let mut opts = ConfigOptions::new(dir.clone());
        opts.home = None;
        opts.xdg_config_home = None;
        let store = ConfigStore::new(opts).unwrap();
        let config = store.for_dir(&dir).unwrap();
        let cop = SpaceInsideReferenceBrackets
            .configure(&config.for_badge_owned(COP_NAME), &config)
            .unwrap();
        let path = dir.join("t.rb");
        let source = SourceFile::from_bytes(path.clone(), src.as_bytes().to_vec());
        let parse = ruby_prism::parse(&source.raw);
        let file = FileContext::new(&path, &source, &parse, &config);
        let mut offenses = cop.investigate(&file);
        offenses.sort_by_key(|o| o.begin);
        let idx = source.line_index();
        let summary = offenses
            .iter()
            .map(|o| {
                let (l, c) = idx.line_col(o.begin);
                (l, c + 1, o.end - o.begin, o.message.clone())
            })
            .collect();
        let mut all = crate::corrector::Corrector::new(source.raw.len());
        for o in &offenses {
            if let Some(c) = &o.corrector {
                all.merge(c).unwrap();
            }
        }
        let _ = std::fs::remove_dir_all(&dir);
        (
            summary,
            String::from_utf8(all.rewrite(&source.raw)).unwrap(),
        )
    }

    fn msg(s: &str) -> String {
        s.to_string()
    }

    #[test]
    fn no_space() {
        let (o, out) = run("a[ 1 ]\nb[1]\nc[ 1 ][ 2 ] = 3\nd[ 1 ] += 2\n", "");
        let m = msg("Do not use space inside reference brackets.");
        assert_eq!(
            o,
            vec![
                (1, 3, 1, m.clone()),
                (1, 5, 1, m.clone()),
                (3, 3, 1, m.clone()),
                (3, 5, 1, m.clone()),
                (3, 8, 1, m.clone()),
                (3, 10, 1, m.clone()),
                (4, 3, 1, m.clone()),
                (4, 5, 1, m.clone()),
            ]
        );
        assert_eq!(out, "a[1]\nb[1]\nc[1][2] = 3\nd[1] += 2\n");
    }

    #[test]
    fn space_and_empty() {
        let (o, out) = run(
            "a[1]\nb[]\nc[  ]\nx[1] { }\na.[](1)\n",
            "  EnforcedStyle: space\n  EnforcedStyleForEmptyBrackets: space\n",
        );
        let m = msg("Use space inside reference brackets.");
        let e = msg("Use one space inside empty reference brackets.");
        assert_eq!(
            o,
            vec![
                (1, 2, 1, m.clone()),
                (1, 4, 1, m.clone()),
                (2, 2, 2, e.clone()),
                (3, 2, 4, e.clone()),
                (4, 2, 1, m.clone()),
                (4, 4, 1, m.clone()),
            ]
        );
        assert_eq!(out, "a[ 1 ]\nb[ ]\nc[ ]\nx[ 1 ] { }\na.[](1)\n");
    }

    #[test]
    fn multiline_and_block() {
        let (o, _) = run("a[ 1,\n  2 ]\nx[ 1 ] do\nend\na[\n]\n", "");
        let m = msg("Do not use space inside reference brackets.");
        let e = msg("Do not use space inside empty reference brackets.");
        assert_eq!(o, vec![(3, 3, 1, m.clone()), (3, 5, 1, m), (5, 2, 3, e)]);
    }
}
