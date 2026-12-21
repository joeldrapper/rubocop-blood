//! `Layout/ArgumentAlignment`, matched on Prism's AST.
//!
//! Upstream (rubocop 1.92.3: the cop, `Alignment`, `AlignmentCorrector`)
//! checks every Parser `send`/`csend`. In Prism terms those are:
//!
//! * a `CallNode`, whose Parser arguments are its arguments plus a `&blk`
//!   block argument (a literal block is not an argument);
//! * the `(send recv :[] args...)` inside `a[i, j] += x` (and `||=`, `&&=`),
//!   whose selector is the brackets.
//!
//! `a[i, j] = x` (and its `masgn`/`for`/`rescue` targets) is `[]=`, which
//! the cop skips; `a.b += x` and friends wrap a send without arguments. A
//! keyword hash is a `hash` without braces (no `kwargs` in RuboCop's
//! builder) and its `pairs` leave out `**splat`s.
//!
//! The cop keeps the file's offenses: an argument inside an earlier offense
//! is reported without a correction, so sends are inspected in Parser's
//! pre-order (a send before its receiver and arguments).
//!
//! `display_column` reads `processed_source.lines`, which a heredoc opened
//! on the last line of code can cut at a body line `__END__`
//! ([`super::util::processed_lines_len`]). A send in an interpolation below
//! that line raises `NoMethodError` (`nil[]`) when the cop measures one of
//! its arguments there: the first argument's column (`with_first_argument`,
//! even on one line) or any argument that begins its line. The cop
//! reproduces the error ([`super::FileContext::cop_error`]) at the send,
//! keeping the offenses (and corrections) it added before.

use super::mixins::alignment::{
    Raised, checked_display_column, configured_indentation_width, line_indentation,
    raise_display_column_error, try_each_bad_alignment, using_tabs,
};
use super::nodes::Kind;
use super::util::alignment_corrector::{self, Indentation, StringRanges};
use super::util::processed_lines_len;
use crate::config::Value;
use crate::offense::{Offense, Severity};
use ruby_prism::{Location, Node};
use std::collections::HashSet;

pub const COP_NAME: &str = "Layout/ArgumentAlignment";

const ALIGN_PARAMS_MSG: &str =
    "Align the arguments of a method call if they span more than one line.";
const FIXED_INDENT_MSG: &str = "Use one level of indentation for arguments following the first line of a multi-line method call.";

/// `RuboCop::Cop::Layout::HashAlignment::SEPARATOR_ALIGNMENT_STYLES`.
const SEPARATOR_ALIGNMENT_STYLES: [&str; 2] = ["EnforcedColonStyle", "EnforcedHashRocketStyle"];

pub struct ArgumentAlignment;

pub const COP: super::Cop = super::Cop {
    status: super::Status::Verified,
    native: Some(&ArgumentAlignment),
    notes: "Verified, 0 diffs: spec corpus (48), 10 corpus repos own config (2,189), 5 repos x {with_fixed_indentation, + IndentationWidth 4, + Layout/IndentationWidth 3, with_first_argument + HashAlignment separator (cop off), fixed + separator, tabs, disabled HashAlignment, Prism 3.4 both styles} (up to 122k); edge cases (CRLF, binary, multibyte/emoji, tabs, heredocs, &., _1/it, directives, index op-assign, l.()) at 2.7/3.1/3.3/3.4; -a/-A 0 diffs on spec, edge cases and sinatra/rubocop-rspec; non-integer widths and non-string/array HashAlignment styles go to the bridge; reproduces upstream's `display_column` NoMethodError on sends in interpolations after a heredoc `__END__` line",
};

#[derive(Debug)]
pub struct Settings {
    /// `EnforcedStyle: with_fixed_indentation`.
    fixed: bool,
    /// `with_first_argument_style? && enforce_hash_argument_with_separator?`:
    /// the cop checks nothing.
    incompatible: bool,
    /// `enforce_hash_argument_with_separator?`.
    separator: bool,
    /// `configured_indentation_width`.
    width: i64,
    indentation: Indentation,
}

/// `enforce_hash_argument_with_separator?`: either style of an enabled
/// `Layout/HashAlignment` `include?('separator')` (a substring for a
/// string, an element for an array).
fn enforce_hash_argument_with_separator(config: &crate::config::Config) -> Result<bool, String> {
    let Some(ha) = config
        .for_cop("Layout/HashAlignment")
        .filter(|c| c.get("Enabled").is_some_and(|v| v.truthy()))
    else {
        return Ok(false);
    };
    for style in SEPARATOR_ALIGNMENT_STYLES {
        let hit = match ha.get(style) {
            None | Some(Value::Nil) => false,
            Some(Value::Str(s)) => s.contains("separator"),
            Some(Value::Array(a)) => a.iter().any(|v| v.ruby_eq(&Value::Str("separator".into()))),
            Some(other) => {
                return Err(format!(
                    "unsupported Layout/HashAlignment {style} {}",
                    other.to_s()
                ));
            }
        };
        if hit {
            return Ok(true);
        }
    }
    Ok(false)
}

impl super::NativeCop for ArgumentAlignment {
    fn name(&self) -> &'static str {
        COP_NAME
    }

    fn native_autocorrect(&self) -> bool {
        true
    }

    fn configure(
        &self,
        cop_config: &crate::config::CopConfig,
        config: &crate::config::Config,
    ) -> Result<Box<dyn super::ConfiguredCop>, String> {
        let (fixed, first) = match cop_config.get("EnforcedStyle") {
            Some(Value::Str(s)) if s == "with_first_argument" => (false, true),
            Some(Value::Str(s)) if s == "with_fixed_indentation" => (true, false),
            other => return Err(format!("unsupported EnforcedStyle {other:?}")),
        };
        let separator = enforce_hash_argument_with_separator(config)?;
        let width = configured_indentation_width(cop_config, config)?;
        let using_tabs = using_tabs(config);
        Ok(Box::new(Settings {
            fixed,
            incompatible: first && separator,
            separator,
            width,
            // The width only matters for tab correction, which this cop
            // never asks for.
            indentation: Indentation {
                using_tabs,
                width: 2,
            },
        }))
    }
}

impl super::ConfiguredCop for Settings {
    fn investigate(&self, file: &super::FileContext<'_>) -> Vec<Offense> {
        if self.incompatible {
            return vec![];
        }
        let mut v = Checker {
            cfg: self,
            file,
            strings: StringRanges::new(&file.source.raw, file.parse),
            lines_len: processed_lines_len(file),
            offenses: vec![],
            seen: HashSet::new(),
        };
        let nodes = file.nodes();
        for id in nodes.ids_of_any(&[
            Kind::CallNode,
            Kind::IndexOperatorWriteNode,
            Kind::IndexOrWriteNode,
            Kind::IndexAndWriteNode,
        ]) {
            v.check_node(nodes.node(id));
        }
        v.offenses
    }
}

/// A Parser `send`/`csend`, as far as the cop looks at it.
struct Send<'pr> {
    name: &'pr [u8],
    /// Parser's arguments (a `&blk` last).
    args: Vec<Node<'pr>>,
    /// The start of `loc.selector` (`nil` for `l.(1)`).
    selector: Option<usize>,
    /// The start of `loc.begin` (the `(` of `l.(1)`).
    opening: Option<usize>,
    /// `loc.dot`.
    dot: bool,
    /// The start of `loc.expression`.
    start: usize,
}

/// `OPERATOR_METHODS` of rubocop-ast.
const OPERATOR_METHODS: [&[u8]; 29] = [
    b"|", b"^", b"&", b"<=>", b"==", b"===", b"=~", b">", b">=", b"<", b"<=", b"<<", b">>", b"+",
    b"-", b"*", b"/", b"%", b"**", b"~", b"+@", b"-@", b"!@", b"~@", b"[]", b"[]=", b"!", b"!=",
    b"!~",
];

fn is_keyword_hash(node: &Node<'_>) -> bool {
    node.as_keyword_hash_node().is_some()
}

/// `hash_type?`: braced or not.
fn is_hash(node: &Node<'_>) -> bool {
    node.as_keyword_hash_node().is_some() || node.as_hash_node().is_some()
}

/// `HashNode#pairs`: the `pair` children (no `kwsplat`).
fn pairs<'pr>(node: &Node<'pr>) -> Vec<Node<'pr>> {
    let elements = if let Some(h) = node.as_keyword_hash_node() {
        h.elements()
    } else if let Some(h) = node.as_hash_node() {
        h.elements()
    } else {
        return vec![];
    };
    elements
        .iter()
        .filter(|e| e.as_assoc_node().is_some())
        .collect()
}

fn args_of<'pr>(
    arguments: Option<ruby_prism::ArgumentsNode<'pr>>,
    block: Option<Node<'pr>>,
) -> Vec<Node<'pr>> {
    let mut args: Vec<Node<'pr>> = arguments
        .map(|a| a.arguments().iter().collect())
        .unwrap_or_default();
    if let Some(b) = block.filter(|b| b.as_block_argument_node().is_some()) {
        args.push(b);
    }
    args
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

impl<'pr> Checker<'_, '_> {
    /// `on_send`.
    fn on_send(&mut self, send: &Send<'pr>) {
        if !multiple_arguments(&send.args) || send.name == b"[]=" || binary_operator_call(send) {
            return;
        }
        let items = self.flattened_arguments(&send.args);
        let Some(first) = items.first() else {
            return;
        };
        let checked = self
            .base_column(send, first.0)
            .and_then(|base| self.check_alignment(&items, base));
        if checked.is_err() {
            raise_display_column_error(self.file, COP_NAME, send.start);
        }
    }

    /// `flattened_arguments`, as ranges.
    fn flattened_arguments(&self, args: &[Node<'pr>]) -> Vec<(usize, usize)> {
        let range = alignment_corrector::node_range;
        if self.cfg.fixed {
            // `arguments_with_last_arg_pairs`.
            let (last, rest) = args.split_last().expect("multiple_arguments");
            let mut items: Vec<(usize, usize)> = rest.iter().map(range).collect();
            if is_keyword_hash(last) {
                if self.cfg.separator {
                    return items;
                }
                items.extend(pairs(last).iter().map(range));
            } else {
                items.push(range(last));
            }
            items
        } else {
            // `arguments_or_first_arg_pairs`.
            let first = &args[0];
            if is_keyword_hash(first) {
                pairs(first).iter().map(range).collect()
            } else {
                args.iter().map(range).collect()
            }
        }
    }

    fn base_column(&self, send: &Send<'pr>, first: usize) -> Result<i64, Raised> {
        let src = self.file.source;
        if self.cfg.fixed {
            // `target_method_lineno`, then the indentation of that line
            // (read from the buffer, never past `processed_source.lines`).
            let anchor = send.selector.or(send.opening).unwrap_or(send.start);
            Ok(line_indentation(src, anchor) as i64 + self.cfg.width)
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

/// `multiple_arguments?`.
fn multiple_arguments(args: &[Node<'_>]) -> bool {
    if args.len() >= 2 {
        return true;
    }
    args.first()
        .is_some_and(|a| is_hash(a) && pairs(a).len() >= 2)
}

/// `binary_operator_call?`: `binary_operation? && !method?(:[]) && !loc.dot`.
fn binary_operator_call(send: &Send<'_>) -> bool {
    let Some(selector) = send.selector else {
        return false;
    };
    OPERATOR_METHODS.contains(&send.name)
        && selector != send.start
        && send.name != b"[]"
        && !send.dot
}

impl Checker<'_, '_> {
    fn check_node(&mut self, node: &Node<'_>) {
        if let Some(node) = node.as_call_node() {
            self.on_send(&Send {
                name: node.name().as_slice(),
                args: args_of(node.arguments(), node.block()),
                selector: node.message_loc().map(|l| l.start() as usize),
                opening: node.opening_loc().map(|l| l.start() as usize),
                dot: node.call_operator_loc().is_some(),
                start: node.location().start() as usize,
            });
        } else if let Some(node) = node.as_index_operator_write_node() {
            self.on_send(&index_send(
                node.call_operator_loc(),
                node.opening_loc(),
                node.arguments(),
                node.block(),
                node.location().start() as usize,
            ));
        } else if let Some(node) = node.as_index_or_write_node() {
            self.on_send(&index_send(
                node.call_operator_loc(),
                node.opening_loc(),
                node.arguments(),
                node.block(),
                node.location().start() as usize,
            ));
        } else if let Some(node) = node.as_index_and_write_node() {
            self.on_send(&index_send(
                node.call_operator_loc(),
                node.opening_loc(),
                node.arguments(),
                node.block(),
                node.location().start() as usize,
            ));
        }
    }
}

/// The `(send recv :[] args...)` of an index operator-assignment.
fn index_send<'pr>(
    dot: Option<Location<'pr>>,
    opening: Location<'pr>,
    arguments: Option<ruby_prism::ArgumentsNode<'pr>>,
    block: Option<ruby_prism::BlockArgumentNode<'pr>>,
    start: usize,
) -> Send<'pr> {
    Send {
        name: b"[]",
        args: args_of(arguments, block.map(|b| b.as_node())),
        selector: Some(opening.start() as usize),
        opening: Some(opening.start() as usize),
        dot: dot.is_some(),
        start,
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
            "rubocop-native-argument-alignment-{}-{}",
            std::process::id(),
            N.fetch_add(1, Ordering::SeqCst)
        ));
        std::fs::create_dir_all(&dir).unwrap();
        std::fs::write(
            dir.join(".rubocop.yml"),
            format!(
                "AllCops:\n  TargetRubyVersion: 3.4\nLayout/ArgumentAlignment:\n  EnforcedStyle: {style}\n"
            ),
        )
        .unwrap();
        let mut opts = ConfigOptions::new(dir.clone());
        opts.home = None;
        opts.xdg_config_home = None;
        let store = ConfigStore::new(opts).unwrap();
        let config = store.for_dir(&dir).unwrap();
        let cop_config = config.for_badge_owned(COP_NAME);
        let cop = ArgumentAlignment.configure(&cop_config, &config).unwrap();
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

    const FIRST: &str = "with_first_argument";
    const FIXED: &str = "with_fixed_indentation";

    #[test]
    fn heredoc_data_marker_line_raises() {
        // `with_first_argument` measures the first argument even on one line.
        let src = "foo(<<~X)\n__END__\n#{bar(a, b)}\nX\n";
        assert_eq!(run(FIRST, src), (vec![], vec![(3, 2)]));
        assert_eq!(run(FIXED, src), (vec![], vec![]));
        // An argument that begins its line.
        let src = "foo(<<~X)\n__END__\n#{bar(a: 1,\n  b: 2)}\nX\n";
        assert_eq!(run(FIRST, src), (vec![], vec![(3, 2)]));
        assert_eq!(run(FIXED, src), (vec![], vec![(3, 2)]));
        // Index op-assign, at its receiver; no pairs to align.
        let src = "foo(<<~X)\n__END__\n#{bar(**a, &b)}\n#{a[1,\n 2] += 3}\nX\n";
        assert_eq!(run(FIRST, src), (vec![], vec![(4, 2)]));
        assert_eq!(run(FIXED, src), (vec![], vec![(4, 2)]));
        // Both sends of a chain start at `bar`.
        let src = "foo(<<~X)\n__END__\n#{bar(1, 2).baz(a,\n  b)}\nX\n";
        assert_eq!(run(FIRST, src), (vec![], vec![(3, 2), (3, 2)]));
        assert_eq!(run(FIXED, src), (vec![], vec![(3, 2)]));
        // A real `__END__` later cuts at the heredoc's line all the same.
        let src = "foo(<<~X)\n__END__\n#{bar(a,\n  b)}\nX\n__END__\nbaz(a,\n  b)\n";
        assert_eq!(run(FIRST, src), (vec![], vec![(3, 2)]));
    }

    #[test]
    fn heredoc_data_marker_line_keeps_earlier_offenses() {
        // An earlier send.
        let src = "foo(<<~X)\n#{bar(a,\n  b)}\n__END__\n#{baz(a,\n    b)}\nX\n";
        assert_eq!(run(FIRST, src), (vec![(3, 2)], vec![(5, 2)]));
        assert_eq!(run(FIXED, src), (vec![], vec![(5, 2)]));
        // An argument of the same send above the cut.
        let src = "foo(<<~X)\n#{bar(a,\n    \"\n__END__\n\",\n b)}\nX\n";
        assert_eq!(run(FIRST, src), (vec![(3, 4)], vec![(2, 2)]));
        assert_eq!(run(FIXED, src), (vec![(3, 4)], vec![(2, 2)]));
        let src = "foo(<<~X)\n#{bar(a,\n    \"\n__END__\n\", b)}\nX\n";
        assert_eq!(run(FIRST, src), (vec![(3, 4)], vec![]));
    }

    #[test]
    fn heredoc_data_marker_line_without_cut() {
        // Code after the heredoc: the last token is past `__END__`.
        let src = "foo(<<~X)\n__END__\n#{bar(a,\n  b)}\nX\nbaz(a,\n  b)\n";
        assert_eq!(run(FIRST, src), (vec![(4, 2), (7, 2)], vec![]));
        // Not exactly `__END__`.
        let src = "foo(<<~X)\n__END__ \n#{bar(a,\n  b)}\nX\n";
        assert_eq!(run(FIRST, src), (vec![(4, 2)], vec![]));
        assert_eq!(run(FIXED, src), (vec![], vec![]));
    }
}
