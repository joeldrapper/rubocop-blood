//! `Layout/ParameterAlignment`, matched on Prism's AST.
//!
//! Upstream (rubocop 1.92.3: the cop, `Alignment`, `AlignmentCorrector`)
//! checks every Parser `def`/`defs`, both a Prism `DefNode`. Parser's
//! `node.arguments` are the children of its `args` node in source order;
//! Prism splits them over `ParametersNode`'s fields (requireds, optionals,
//! rest, posts, keywords, keyword rest, block), so they are gathered and
//! sorted by position. Each Parser argument's expression is its Prism
//! node's location: `a`, `a = 1`, `*a`/`*`, `a:`, `a: 1`, `**a`/`**`,
//! `**nil` (`kwnilarg`), `&b`/`&` and `...` (`forward_arg`).
//!
//! The cop keeps the file's offenses: a parameter inside an earlier offense
//! (a `def` in a default value) is reported without a correction, so defs
//! are inspected in Parser's pre-order.
//!
//! `display_column` reads `processed_source.lines`, which a heredoc opened
//! on the last line of code can cut at a body line `__END__`
//! ([`super::util::processed_lines_len`]). A def in an interpolation below
//! that line raises `NoMethodError` (`nil[]`) when the cop measures one of
//! its parameters there: the first parameter's column
//! (`with_first_parameter`, even on one line) or any parameter that begins
//! its line. The cop reproduces the error ([`super::FileContext::cop_error`])
//! at the def, keeping the offenses (and corrections) it added before.

use super::mixins::alignment::{
    Raised, checked_display_column, configured_indentation_width, line_indentation,
    raise_display_column_error, try_each_bad_alignment, using_tabs,
};
use super::util::alignment_corrector::{self, Indentation, StringRanges};
use super::util::processed_lines_len;
use crate::config::Value;
use crate::offense::{Offense, Severity};
use ruby_prism::{Node, Visit};
use std::collections::HashSet;

pub const COP_NAME: &str = "Layout/ParameterAlignment";

const ALIGN_PARAMS_MSG: &str =
    "Align the parameters of a method definition if they span more than one line.";
const FIXED_INDENT_MSG: &str = "Use one level of indentation for parameters following the first line of a multi-line method definition.";

pub struct ParameterAlignment;

pub const COP: super::Cop = super::Cop {
    status: super::Status::Verified,
    native: Some(&ParameterAlignment),
    notes: "0 diffs incl. -a/-A: spec corpus (g01-g05), 5 default repos, edge + 2.4k generated defs; both styles, IndentationWidth (cop 4, Layout/IndentationWidth 3), tabs (~34k offenses); reproduces upstream's `display_column` NoMethodError on defs in interpolations after a heredoc `__END__` line",
};

#[derive(Debug)]
pub struct Settings {
    /// `fixed_indentation?`.
    fixed: bool,
    /// `configured_indentation_width`.
    width: i64,
    indentation: Indentation,
}

impl super::NativeCop for ParameterAlignment {
    fn name(&self) -> &'static str {
        COP_NAME
    }

    fn configure(
        &self,
        cop_config: &crate::config::CopConfig,
        config: &crate::config::Config,
    ) -> Result<Box<dyn super::ConfiguredCop>, String> {
        // `cop_config['EnforcedStyle'] == 'with_fixed_indentation'`: any
        // other value is `with_first_parameter`.
        let fixed = matches!(
            cop_config.get("EnforcedStyle"),
            Some(Value::Str(s)) if s == "with_fixed_indentation"
        );
        // Only `base_column` reads the width, and only for the fixed style.
        let width = if fixed {
            configured_indentation_width(cop_config, config)?
        } else {
            0
        };
        Ok(Box::new(Settings {
            fixed,
            width,
            // The width only matters for tab correction, which this cop
            // never asks for.
            indentation: Indentation {
                using_tabs: using_tabs(config),
                width: 2,
            },
        }))
    }

    fn native_autocorrect(&self) -> bool {
        true
    }
}

impl super::ConfiguredCop for Settings {
    fn investigate(&self, file: &super::FileContext<'_>) -> Vec<Offense> {
        let mut v = Checker {
            cfg: self,
            file,
            strings: StringRanges::new(&file.source.raw, file.parse),
            lines_len: processed_lines_len(file),
            offenses: vec![],
            seen: HashSet::new(),
        };
        v.visit(&file.parse.node());
        v.offenses
    }
}

/// Parser's `args` children of a def's parameters, in source order.
fn arguments(params: &ruby_prism::ParametersNode<'_>) -> Vec<(usize, usize)> {
    let mut nodes: Vec<Node<'_>> = params.requireds().iter().collect();
    nodes.extend(params.optionals().iter());
    nodes.extend(params.rest());
    nodes.extend(params.posts().iter());
    nodes.extend(params.keywords().iter());
    nodes.extend(params.keyword_rest());
    nodes.extend(params.block());
    let mut ranges: Vec<(usize, usize)> =
        nodes.iter().map(alignment_corrector::node_range).collect();
    ranges.sort_unstable();
    ranges
}

struct Checker<'a, 'f> {
    cfg: &'a Settings,
    file: &'a super::FileContext<'f>,
    strings: StringRanges,
    /// `processed_source.lines.size` (see [`processed_lines_len`]).
    lines_len: usize,
    /// `@current_offenses`.
    offenses: Vec<Offense>,
    /// `current_offense_locations`.
    seen: HashSet<(usize, usize)>,
}

impl Checker<'_, '_> {
    /// `on_def` / `on_defs`.
    fn on_def(&mut self, node: &ruby_prism::DefNode<'_>) {
        let Some(params) = node.parameters() else {
            return;
        };
        let args = arguments(&params);
        if args.len() < 2 {
            return;
        }
        let checked = self
            .base_column(node, args[0].0)
            .and_then(|base| self.check_alignment(&args, base));
        if checked.is_err() {
            raise_display_column_error(self.file, COP_NAME, node.location().start() as usize);
        }
    }

    /// `base_column`: one indentation width past the indentation of the
    /// `def` keyword's line (`target_method_lineno`), or the display column
    /// of the first parameter.
    /// The keyword's line is read from the buffer, never past
    /// `processed_source.lines`.
    fn base_column(&self, node: &ruby_prism::DefNode<'_>, first: usize) -> Result<i64, Raised> {
        let src = self.file.source;
        if self.cfg.fixed {
            let keyword = node.def_keyword_loc().start() as usize;
            Ok(line_indentation(src, keyword) as i64 + self.cfg.width)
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

    /// `check_alignment`'s `@current_offenses` test, then `register_offense`
    /// with `autocorrect` (`AlignmentCorrector.correct`, or nothing for a
    /// parameter inside an earlier offense).
    fn register(&mut self, begin: usize, end: usize, delta: i64) {
        let within_earlier = self
            .offenses
            .iter()
            .any(|o| begin >= o.begin && end <= o.end);
        if !self.seen.insert((begin, end)) {
            return;
        }
        let (edits, corrector) = if within_earlier {
            (vec![], None)
        } else {
            let src = &self.file.source.raw;
            let edits = alignment_corrector::correct(
                src,
                &self.strings,
                begin,
                end,
                delta,
                false,
                self.cfg.indentation,
            );
            let corrector = alignment_corrector::corrector(src, |c| {
                alignment_corrector::correct_into(
                    c,
                    src,
                    &self.strings,
                    begin,
                    end,
                    delta,
                    false,
                    self.cfg.indentation,
                )
            });
            (edits, corrector)
        };
        self.offenses.push(Offense {
            cop_name: COP_NAME.to_string(),
            severity: Severity::Convention,
            message: if self.cfg.fixed {
                FIXED_INDENT_MSG
            } else {
                ALIGN_PARAMS_MSG
            }
            .to_string(),
            begin,
            end,
            correctable: !edits.is_empty(),
            edits,
            corrector,
            ..Default::default()
        });
    }
}

impl<'pr> Visit<'pr> for Checker<'_, '_> {
    fn visit_def_node(&mut self, node: &ruby_prism::DefNode<'pr>) {
        self.on_def(node);
        ruby_prism::visit_def_node(self, node);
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
            "rubocop-native-parameter-alignment-{}-{}",
            std::process::id(),
            N.fetch_add(1, Ordering::SeqCst)
        ));
        std::fs::create_dir_all(&dir).unwrap();
        std::fs::write(
            dir.join(".rubocop.yml"),
            format!(
                "AllCops:\n  TargetRubyVersion: 3.4\nLayout/ParameterAlignment:\n  EnforcedStyle: {style}\n"
            ),
        )
        .unwrap();
        let mut opts = ConfigOptions::new(dir.clone());
        opts.home = None;
        opts.xdg_config_home = None;
        let store = ConfigStore::new(opts).unwrap();
        let config = store.for_dir(&dir).unwrap();
        let cop_config = config.for_badge_owned(COP_NAME);
        let cop = ParameterAlignment.configure(&cop_config, &config).unwrap();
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

    const FIRST: &str = "with_first_parameter";
    const FIXED: &str = "with_fixed_indentation";

    #[test]
    fn heredoc_data_marker_line_raises() {
        // `with_first_parameter` measures the first parameter even on one line.
        let src = "foo(<<~X)\n__END__\n#{def bar(a, b); end}\nX\n";
        assert_eq!(run(FIRST, src), (vec![], vec![(3, 2)]));
        assert_eq!(run(FIXED, src), (vec![], vec![]));
        // A parameter that begins its line.
        let src = "foo(<<~X)\n__END__\n#{def bar(a,\n  b); end}\nX\n";
        assert_eq!(run(FIRST, src), (vec![], vec![(3, 2)]));
        assert_eq!(run(FIXED, src), (vec![], vec![(3, 2)]));
        // At the def, mid-line.
        let src = "foo(<<~X)\n__END__\n#{\"x\"}#{def bar(a, b)\n end}\nX\n";
        assert_eq!(run(FIRST, src), (vec![], vec![(3, 8)]));
        // A real `__END__` later cuts at the heredoc's line all the same.
        let src = "foo(<<~X)\n__END__\n#{def bar(a, b); end}\nX\n__END__\ndef baz(a,\n  b); end\n";
        assert_eq!(run(FIRST, src), (vec![], vec![(3, 2)]));
    }

    #[test]
    fn heredoc_data_marker_line_keeps_earlier_offenses() {
        // An earlier def.
        let src = "foo(<<~X)\n#{def bar(a,\n  b); end}\n__END__\n#{def baz(a,\n    b); end}\nX\n";
        assert_eq!(run(FIRST, src), (vec![(3, 2)], vec![(5, 2)]));
        assert_eq!(run(FIXED, src), (vec![], vec![(5, 2)]));
        // A parameter of the same def above the cut.
        let src = "foo(<<~X)\n#{def bar(a,\n    b = \"\n__END__\n\",\n c); end}\nX\n";
        assert_eq!(run(FIRST, src), (vec![(3, 4)], vec![(2, 2)]));
        let src = "foo(<<~X)\n#{def bar(a,\n    b = \"\n__END__\n\", c); end}\nX\n";
        assert_eq!(run(FIRST, src), (vec![(3, 4)], vec![]));
    }

    #[test]
    fn heredoc_data_marker_line_without_cut() {
        // Code after the heredoc: the last token is past `__END__`.
        let src = "foo(<<~X)\n__END__\n#{def bar(a,\n  b); end}\nX\ndef baz(a,\n  b); end\n";
        assert_eq!(run(FIRST, src), (vec![(4, 2), (7, 2)], vec![]));
        // Not exactly `__END__`.
        let src = "foo(<<~X)\n__END__ \n#{def bar(a,\n  b); end}\nX\n";
        assert_eq!(run(FIRST, src), (vec![(4, 2)], vec![]));
        assert_eq!(run(FIXED, src), (vec![], vec![]));
    }
}
