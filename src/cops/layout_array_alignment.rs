//! `Layout/ArrayAlignment`, matched on Prism's AST.
//!
//! Upstream (rubocop 1.92.3: the cop, `Alignment`, `AlignmentCorrector`)
//! checks every Parser `array` with two or more children whose parent is
//! not a `masgn`. In Prism terms those are:
//!
//! * an `ArrayNode` (bracketed, `%w`/`%i` and friends, or the bare
//!   right-hand side of `a = 1, 2`), skipped when it is the value of a
//!   `MultiWriteNode`;
//! * the exception list of a `RescueNode` (`rescue A, B`), which Parser
//!   wraps in an `array` under the `resbody`.
//!
//! The Parser parent of a bare `ArrayNode` (its line is the fixed style's
//! anchor) is the nearest enclosing branch node the visitor enters: an
//! `ArgumentsNode` (`a.b = 1, 2`) is visited as a typed child and so never
//! enters the stack, leaving the `CallNode` (Parser's `send`) on top.
//!
//! The cop keeps the file's offenses: an element inside an earlier offense
//! is reported without a correction, so arrays are inspected in Parser's
//! pre-order (an array before its elements). Corrections are
//! `AlignmentCorrector`'s `insert_before`/`remove` calls, as a corrector.
//!
//! `display_column` reads `processed_source.lines`, which a heredoc opened
//! on the last line of code can cut at a body line `__END__`
//! ([`super::util::processed_lines_len`]). An array in an interpolation
//! below that line raises `NoMethodError` (`nil[]`) when the cop measures
//! one of its elements there: the first element's column
//! (`with_first_element`, even on one line) or any element that begins its
//! line. The fixed style's base reads the buffer and never raises. The cop
//! reproduces the error ([`super::FileContext::cop_error`]) at the array,
//! keeping the offenses (and corrections) it added before.

use super::mixins::alignment::{
    Raised, checked_display_column, raise_display_column_error, try_each_bad_alignment,
};
use super::nodes::Kind;
use super::util::alignment_corrector::{self, Indentation, StringRanges};
use super::util::{is_space, line_start_of, processed_lines_len};
use crate::config::Value;
use crate::corrector::Corrector;
use crate::offense::{Offense, Severity};
use ruby_prism::Node;
use std::collections::HashSet;

pub const COP_NAME: &str = "Layout/ArrayAlignment";

const ALIGN_ELEMENTS_MSG: &str =
    "Align the elements of an array literal if they span more than one line.";
const FIXED_INDENT_MSG: &str =
    "Use one level of indentation for elements following the first line of a multi-line array.";

pub struct ArrayAlignment;

pub const COP: super::Cop = super::Cop {
    status: super::Status::Verified,
    native: Some(&ArrayAlignment),
    notes: "Verified 0 diffs: spec corpus (21), corpus src+default own config (1073), src under with_fixed_indentation (default width, IndentationWidth 4, Layout/IndentationWidth 3 + tabs), with_first_element + IndentationWidth 4 + tabs, Prism 3.4 both styles; adversarial (CRLF, multibyte, binary, heredocs, &., it/_1, directives, nesting, rescue lists, unbracketed rhs) at 2.7/3.0/3.3/3.4; -a/-A identical on spec, adversarial, sinatra and mastodon. Non-integer widths go to the bridge. Reproduces upstream's `display_column` NoMethodError on arrays in interpolations after a heredoc `__END__` line.",
};

#[derive(Debug)]
pub struct Settings {
    /// `EnforcedStyle: with_fixed_indentation`.
    fixed: bool,
    /// `configured_indentation_width`.
    width: i64,
    indentation: Indentation,
}

/// `cop_config['IndentationWidth'] || config.for_cop('Layout/IndentationWidth')['Width'] || 2`.
fn configured_indentation_width(
    cop_config: &crate::config::CopConfig,
    config: &crate::config::Config,
) -> Result<i64, String> {
    let iw = config.for_cop("Layout/IndentationWidth");
    for v in [
        cop_config.get("IndentationWidth"),
        iw.and_then(|c| c.get("Width")),
    ]
    .into_iter()
    .flatten()
    {
        match v {
            Value::Nil | Value::Bool(false) => {}
            Value::Int(i) => return Ok(*i),
            other => return Err(format!("unsupported indentation width {}", other.to_s())),
        }
    }
    Ok(2)
}

impl super::NativeCop for ArrayAlignment {
    fn name(&self) -> &'static str {
        COP_NAME
    }

    fn configure(
        &self,
        cop_config: &crate::config::CopConfig,
        config: &crate::config::Config,
    ) -> Result<Box<dyn super::ConfiguredCop>, String> {
        // `fixed_indentation?` compares with `with_fixed_indentation`; any
        // other value behaves as `with_first_element`.
        let fixed = matches!(
            cop_config.get("EnforcedStyle"),
            Some(Value::Str(s)) if s == "with_fixed_indentation"
        );
        // Only the fixed style reads the width.
        let width = if fixed {
            configured_indentation_width(cop_config, config)?
        } else {
            0
        };
        let using_tabs = config
            .for_cop("Layout/IndentationStyle")
            .and_then(|c| c.str("EnforcedStyle"))
            == Some("tabs");
        Ok(Box::new(Settings {
            fixed,
            width,
            // The width only matters for tab correction, which this cop
            // never asks for.
            indentation: Indentation {
                using_tabs,
                width: 2,
            },
        }))
    }

    /// `bench/difftest.rb --autocorrect a` and `A`: 0 diffs.
    fn native_autocorrect(&self) -> bool {
        true
    }
}

impl super::ConfiguredCop for Settings {
    fn investigate(&self, file: &super::FileContext<'_>) -> Vec<Offense> {
        let mut v = Checker {
            cfg: self,
            file,
            strings: std::cell::OnceCell::new(),
            lines_len: processed_lines_len(file),
            offenses: vec![],
            seen: HashSet::new(),
        };
        let nodes = file.nodes();
        for id in nodes.ids_of_any(&[Kind::ArrayNode, Kind::RescueNode]) {
            let node = nodes.node(id);
            match node.as_array_node() {
                Some(array) => {
                    // The old walk's stack held the branch nodes entered
                    // through `visit` (an `ArrayNode` always is): its parent
                    // there is the innermost such ancestor.
                    let parent = nodes
                        .ancestors(id)
                        .find(|&a| nodes.entered(a))
                        .map(|a| nodes.node(a));
                    v.on_array_node(&array, parent);
                }
                None => v.on_rescue_node(&node.as_rescue_node().unwrap()),
            }
        }
        v.offenses
    }
}

struct Checker<'a, 'f> {
    cfg: &'a Settings,
    file: &'a super::FileContext<'f>,
    /// Built on first use (it walks the tree).
    strings: std::cell::OnceCell<StringRanges>,
    /// `processed_source.lines.size` (see [`processed_lines_len`]).
    lines_len: usize,
    /// `@current_offenses`.
    offenses: Vec<Offense>,
    /// `current_offense_locations`.
    seen: HashSet<(usize, usize)>,
}

impl Checker<'_, '_> {
    /// `on_array` with the array's start (where an error is reported; its
    /// first child's when `None`), its children and the start of the line
    /// `target_method_lineno` names.
    fn on_array(&mut self, at: Option<usize>, children: &[Node<'_>], anchor: usize) {
        if children.len() < 2 {
            return;
        }
        let items: Vec<(usize, usize)> = children
            .iter()
            .map(alignment_corrector::node_range)
            .collect();
        let checked = self
            .base_column(items[0].0, anchor)
            .and_then(|base| self.check_alignment(&items, base));
        if checked.is_err() {
            raise_display_column_error(self.file, COP_NAME, at.unwrap_or(items[0].0));
        }
    }

    fn base_column(&self, first: usize, anchor: usize) -> Result<i64, Raised> {
        let src = self.file.source;
        if self.cfg.fixed {
            // `/\S.*/.match(line).begin(0)`: the indentation of the line.
            let start = line_start_of(src, anchor);
            let indentation = src.raw[start..]
                .iter()
                .take_while(|&&b| is_space(b))
                .count();
            Ok(indentation as i64 + self.cfg.width)
        } else {
            Ok(checked_display_column(src, self.lines_len, first)? as i64)
        }
    }

    /// `check_alignment` with `each_bad_alignment`.
    fn check_alignment(&mut self, items: &[(usize, usize)], base: i64) -> Result<(), Raised> {
        let src = self.file.source;
        let lines_len = self.lines_len;
        try_each_bad_alignment(src, lines_len, items, base, |begin, end, delta| {
            self.register(begin, end, delta)
        })
    }

    fn register(&mut self, begin: usize, end: usize, delta: i64) {
        let within_earlier = self
            .offenses
            .iter()
            .any(|o| begin >= o.begin && end <= o.end);
        if !self.seen.insert((begin, end)) {
            return;
        }
        let raw = &self.file.source.raw;
        let edits = if within_earlier {
            vec![]
        } else {
            alignment_corrector::correct(
                raw,
                self.strings
                    .get_or_init(|| StringRanges::new(raw, self.file.parse)),
                begin,
                end,
                delta,
                false,
                self.cfg.indentation,
            )
        };
        // `autocorrect_line`: an empty range is `insert_before`, anything
        // else `remove`.
        let corrector = (!edits.is_empty()).then(|| {
            let mut c = Corrector::new(raw.len());
            for e in &edits {
                // One edit per line: these never clobber.
                let _ = if e.begin == e.end {
                    c.insert_before(e.begin, e.end, e.replacement.clone())
                } else {
                    c.remove(e.begin, e.end)
                };
            }
            c
        });
        self.offenses.push(Offense {
            cop_name: COP_NAME.to_string(),
            severity: Severity::Convention,
            message: if self.cfg.fixed {
                FIXED_INDENT_MSG
            } else {
                ALIGN_ELEMENTS_MSG
            }
            .to_string(),
            begin,
            end,
            correctable: corrector.is_some(),
            corrector,
            ..Default::default()
        });
    }
}

impl Checker<'_, '_> {
    fn on_array_node<'pr>(
        &mut self,
        node: &ruby_prism::ArrayNode<'pr>,
        parent: Option<&Node<'pr>>,
    ) {
        let masgn = parent.is_some_and(|p| p.as_multi_write_node().is_some());
        if !masgn {
            // `target_method_lineno`: the array's line when bracketed,
            // else its parent's.
            let anchor = match (node.opening_loc(), parent) {
                (Some(_), _) | (None, None) => node.location().start(),
                (None, Some(p)) => p.location().start(),
            } as usize;
            let children: Vec<Node<'pr>> = node.elements().iter().collect();
            self.on_array(Some(node.location().start() as usize), &children, anchor);
        }
    }

    fn on_rescue_node<'pr>(&mut self, node: &ruby_prism::RescueNode<'pr>) {
        // The `resbody`'s `array`, which starts at its first exception; its
        // parent's line is the `rescue`'s.
        let children: Vec<Node<'pr>> = node.exceptions().iter().collect();
        self.on_array(None, &children, node.location().start() as usize);
    }
}

#[cfg(test)]
mod tests {
    //! Expectations taken from upstream RuboCop 1.92.3.

    use super::*;
    use crate::config::{ConfigOptions, ConfigStore};
    use crate::cops::{FileContext, NativeCop};
    use crate::source::SourceFile;
    use std::sync::atomic::{AtomicUsize, Ordering};

    static N: AtomicUsize = AtomicUsize::new(0);

    /// The (1-based line, 0-based column) of each offense and each error.
    type Run = (Vec<(usize, usize)>, Vec<(u64, u64)>);

    fn run(style: &str, src: &str) -> Run {
        let dir = std::env::temp_dir().join(format!(
            "rubocop-native-array-alignment-{}-{}",
            std::process::id(),
            N.fetch_add(1, Ordering::SeqCst)
        ));
        std::fs::create_dir_all(&dir).unwrap();
        std::fs::write(
            dir.join(".rubocop.yml"),
            format!(
                "AllCops:\n  TargetRubyVersion: 3.4\nLayout/ArrayAlignment:\n  EnforcedStyle: {style}\n"
            ),
        )
        .unwrap();
        let mut opts = ConfigOptions::new(dir.clone());
        opts.home = None;
        opts.xdg_config_home = None;
        let store = ConfigStore::new(opts).unwrap();
        let config = store.for_dir(&dir).unwrap();
        let cop_config = config.for_badge_owned(COP_NAME);
        let cop = ArrayAlignment.configure(&cop_config, &config).unwrap();
        let path = dir.join("t.rb");
        let source = SourceFile::from_bytes(path.clone(), src.as_bytes().to_vec());
        let parse = ruby_prism::parse(&source.raw);
        let file = FileContext::new(&path, &source, &parse, &config);
        let offenses = cop.investigate(&file);
        let idx = source.line_index();
        let offenses = offenses.iter().map(|o| idx.line_col(o.begin)).collect();
        let errors = file
            .errors
            .borrow()
            .iter()
            .map(|e| {
                assert_eq!(e.cop, COP_NAME);
                assert_eq!(e.class, "NoMethodError");
                assert_eq!(e.message, "undefined method `[]' for nil");
                (e.line.unwrap(), e.column.unwrap())
            })
            .collect();
        let _ = std::fs::remove_dir_all(&dir);
        (offenses, errors)
    }

    const FIRST: &str = "with_first_element";
    const FIXED: &str = "with_fixed_indentation";

    #[test]
    fn heredoc_data_marker_line_raises() {
        // `with_first_element` measures the first element even on one line.
        let src = "foo(<<~X)\n__END__\n#{[a, b]}\nX\n";
        assert_eq!(run(FIRST, src), (vec![], vec![(3, 2)]));
        assert_eq!(run(FIXED, src), (vec![], vec![]));
        // An element that begins its line.
        let src = "foo(<<~X)\n__END__\n#{[a,\n  b]}\nX\n";
        assert_eq!(run(FIRST, src), (vec![], vec![(3, 2)]));
        assert_eq!(run(FIXED, src), (vec![], vec![(3, 2)]));
        // A `rescue` list, at its first exception.
        let src = "foo(<<~X)\n__END__\n#{begin\n  1\nrescue A,\n  B\n  2\nend}\nX\n";
        assert_eq!(run(FIRST, src), (vec![], vec![(5, 7)]));
        assert_eq!(run(FIXED, src), (vec![], vec![(5, 7)]));
        // A bare right-hand side, at its first element; not a `masgn`'s.
        let src = "foo(<<~X)\n__END__\n#{a = 1,\n  2}\n#{x.y = 3, 4}\nX\n";
        assert_eq!(run(FIRST, src), (vec![], vec![(3, 6), (5, 8)]));
        assert_eq!(run(FIXED, src), (vec![], vec![(3, 6)]));
        let src = "foo(<<~X)\n__END__\n#{a, b = 1,\n  2}\nX\n";
        assert_eq!(run(FIRST, src), (vec![], vec![]));
    }

    #[test]
    fn heredoc_data_marker_line_keeps_earlier_offenses() {
        // An earlier array.
        let src = "foo(<<~X)\n#{[a,\n  b]}\n__END__\n#{[c,\n    d]}\nX\n";
        assert_eq!(run(FIRST, src), (vec![(3, 2)], vec![(5, 2)]));
        assert_eq!(run(FIXED, src), (vec![], vec![(5, 2)]));
        // An element of the same array above the cut.
        let src = "foo(<<~X)\n#{[a,\n    \"\n__END__\n\",\n b]}\nX\n";
        assert_eq!(run(FIRST, src), (vec![(3, 4)], vec![(2, 2)]));
        assert_eq!(run(FIXED, src), (vec![(3, 4)], vec![(2, 2)]));
        let src = "foo(<<~X)\n#{[a,\n    \"\n__END__\n\", b]}\nX\n";
        assert_eq!(run(FIRST, src), (vec![(3, 4)], vec![]));
    }

    #[test]
    fn heredoc_data_marker_line_without_cut() {
        // Code after the heredoc: the last token is past `__END__`.
        let src = "foo(<<~X)\n__END__\n#{[a,\n  b]}\nX\nbar = [a,\n  b]\n";
        assert_eq!(run(FIRST, src), (vec![(4, 2), (7, 2)], vec![]));
        // Not exactly `__END__`.
        let src = "foo(<<~X)\n__END__ \n#{[a,\n  b]}\nX\n";
        assert_eq!(run(FIRST, src), (vec![(4, 2)], vec![]));
        assert_eq!(run(FIXED, src), (vec![], vec![]));
    }
}
