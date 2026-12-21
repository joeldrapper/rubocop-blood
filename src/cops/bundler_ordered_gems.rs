//! `Bundler/OrderedGems`, matched on Prism's AST.
//!
//! Upstream (rubocop 1.92.3) searches the whole AST (`def_node_search`, Parser
//! pre-order) for `(:send nil? :gem str ...)`: a `gem` call without receiver
//! whose first argument is a Parser `str`. Each consecutive pair (previous,
//! current) of those, in search order, is an offense on `current` when
//! `current` starts on the line right after `previous` ends and
//! `current`'s canonical name sorts before `previous`'s. All of that, the
//! message and the correction, is the shared mixin [`ordered_gem_node`]
//! (upstream's `OrderedGemNode` and `OrderedGemCorrector`), which
//! `Gemspec/OrderedDependencies` reuses with its own node matcher.
//!
//! Parser shapes over Prism:
//!
//! * the `send`: a `CallNode` without receiver (so never `csend`) named
//!   `gem`; with a literal block it is the `send` inside Parser's `block`
//!   (its range stops before the block);
//! * Parser `str` (see [`ordered_gem_node::parser_str`]): a `StringNode`
//!   Parser does not split into a `dstr` (a non-heredoc literal spanning
//!   lines, a heredoc whose body is not exactly one line), or `__FILE__`;
//! * the search order is Prism's visit order, which follows Parser's child
//!   order for every node a `gem` call can sit in.
//!
//! `TreatCommentsAsGroupSeparators: false` reads the first comment
//! `ast_with_comments` associates with a declaration: see
//! [`ordered_gem_node`] for how Parser's `Comment::Associator` is replayed.

use crate::config::{Config, CopConfig};
use crate::offense::Offense;
use ruby_prism::CallNode;

pub const COP_NAME: &str = "Bundler/OrderedGems";

const MSG: &str = "Gems should be sorted in an alphabetical order within their section of the Gemfile. Gem `%<previous>s` should appear before `%<current>s`.";

pub const COP: super::Cop = super::Cop {
    status: super::Status::Verified,
    native: Some(&OrderedGems),
    notes: "0 diffs: spec corpus, 10 corpus variants (copdiff + difftest), -a/-A (corpus + spec mini corpus); fixtures (offenses, emacs output, errors, -a/-A corrected files) for TreatCommentsAsGroupSeparators true/false x ConsiderPunctuation true/false, Include (Gemfile, gems.rb, *.gemfile, overridden), Preview without --only, leading/trailing/inline/indented comments, shebang+magic+encoding comments, =begin docs, blank lines, multi-line gem calls, heredoc first/later arguments, literal and &blk blocks, modifier if/unless, gems nested in calls/blocks/_1/it (TargetRubyVersion 2.6/3.4)/begin-rescue/def, dstr/xstr/%-literals/symbols/__FILE__, CRLF + ISO-8859-1, non-ASCII and invalid UTF-8 names (ArgumentError), no final newline",
};

pub struct OrderedGems;

struct Cfg {
    opts: ordered_gem_node::Options,
}

impl super::NativeCop for OrderedGems {
    fn name(&self) -> &'static str {
        COP_NAME
    }

    fn configure(
        &self,
        cop_config: &CopConfig,
        _config: &Config,
    ) -> Result<Box<dyn super::ConfiguredCop>, String> {
        Ok(Box::new(Cfg {
            opts: ordered_gem_node::Options::from_config(cop_config),
        }))
    }

    fn native_autocorrect(&self) -> bool {
        true
    }
}

/// `(:send nil? :gem str ...)`, but for the `str`, which
/// [`ordered_gem_node::declarations`] checks.
fn gem_call(call: &CallNode<'_>) -> bool {
    call.receiver().is_none() && call.name().as_slice() == b"gem"
}

impl super::ConfiguredCop for Cfg {
    fn investigate(&self, file: &super::FileContext<'_>) -> Vec<Offense> {
        // `check` needs two declarations: without two `gem` calls, skip the
        // mixin's walk.
        if file
            .nodes()
            .calls()
            .filter(|(_, c)| gem_call(c))
            .nth(1)
            .is_none()
        {
            return vec![];
        }
        let decls = ordered_gem_node::declarations(file, gem_call);
        ordered_gem_node::check(
            file,
            &decls,
            &self.opts,
            COP_NAME,
            |previous, current| {
                MSG.replace("%<previous>s", previous)
                    .replace("%<current>s", current)
            },
            |_, _| true,
        )
    }
}

/// Upstream's `OrderedGemNode` mixin and `OrderedGemCorrector`, shared by
/// `Bundler/OrderedGems` and `Gemspec/OrderedDependencies`.
///
/// # Using it
///
/// 1. [`Options::from_config`] reads `TreatCommentsAsGroupSeparators` and
///    `ConsiderPunctuation` (Ruby truthiness, as `cop_config[...]`).
/// 2. [`declarations`] walks the file once and returns every declaration
///    in Parser's `def_node_search` order: a `CallNode` the cop's predicate
///    accepts (its matcher minus the first argument) whose first Parser
///    argument is a `str` ([`parser_str`]). The predicate decides `send`
///    vs `csend` and the receiver; e.g. `Gemspec/OrderedDependencies`
///    wants `!is_safe_navigation()`, an `lvar` receiver and one of its
///    three method names.
/// 3. [`check`] is `on_new_investigation`'s `each_cons(2)` loop:
///    `consecutive_lines?`, then `case_insensitive_out_of_order?`, then the
///    cop's extra condition (`same_group`, e.g. equal
///    [`Declaration::method`]s), then `register_offense` with the message
///    built by `message(previous: gem_name(current), current:
///    gem_name(previous))`, as upstream's `format(MSG, ...)`. Offenses are
///    `convention` (both cops' department default) on the current
///    declaration's `send` range, with `OrderedGemCorrector`'s correction.
///    An invalid UTF-8 name raises upstream (`String#tr` / `#downcase`);
///    that is recorded as the cop's error and the loop stops.
///
/// # Comment association
///
/// With `TreatCommentsAsGroupSeparators: false` a declaration starts at the
/// first comment `processed_source.ast_with_comments` associates with it
/// (`get_source_range`). Parser's associator gives each comment (after
/// skipping a leading shebang, magic and encoding comment) to the first
/// node, in pre-order with children in source order, that it precedes
/// (leading; never a `begin` node) or that it ends inside or shares its
/// last line with (trailing, after the node's children). For a declaration
/// `G` that reduces to positions:
///
/// * a leading comment ends at or before `G` starts, after the end of every
///   node that ends before `G` starts and not on that end's line, and
///   after the start of every non-`begin` ancestor of `G` (one starting
///   where `G` starts, such as a modifier `if`, an assignment or a `block`
///   around `G`, takes them all);
/// * a trailing comment comes after `G`'s last argument, not on its last
///   line, and ends inside `G` or on `G`'s last line.
///
/// The walk records node ends and ancestor starts from Prism, adding the
/// Parser nodes Prism lacks that can matter (the `send` of a `block`, a
/// `def`'s parenthesised `args`, the `rescue`/`ensure` node that starts
/// at a `begin` body) and leaving out Prism wrappers Parser lacks.
pub mod ordered_gem_node {
    use crate::config::CopConfig;
    use crate::cops::FileContext;
    use crate::cops::style_string_literals::line_chunks;
    use crate::cops::util::send_range;
    use crate::corrector::Corrector;
    use crate::offense::{Offense, Severity};
    use ruby_prism::{BeginNode, CallNode, Node, Visit};
    use std::sync::OnceLock;

    /// The mixin's configuration keys.
    #[derive(Debug, Clone, Copy)]
    pub struct Options {
        /// `TreatCommentsAsGroupSeparators`.
        pub comments_as_separators: bool,
        /// `ConsiderPunctuation`.
        pub consider_punctuation: bool,
    }

    impl Options {
        pub fn from_config(cop_config: &CopConfig) -> Options {
            let truthy = |k: &str| cop_config.get(k).is_some_and(|v| v.truthy());
            Options {
                comments_as_separators: truthy("TreatCommentsAsGroupSeparators"),
                consider_punctuation: truthy("ConsiderPunctuation"),
            }
        }
    }

    /// One matched declaration (a Parser `send`).
    #[derive(Debug, Clone)]
    pub struct Declaration {
        /// The `send`'s range (`node.source_range`), without a literal block.
        pub begin: usize,
        pub end: usize,
        /// `gem_name`: the first argument's `str_content`.
        pub name: Vec<u8>,
        /// The method name (`node.method_name`).
        #[allow(dead_code)] // for `Gemspec/OrderedDependencies`
        pub method: Vec<u8>,
        /// End of the `send`'s last Parser child (its last argument).
        args_end: usize,
        /// Inside a Parser `block` starting where the `send` starts.
        block: bool,
        /// Latest start of a non-`begin` Parser ancestor.
        ancestor_begin: Option<usize>,
    }

    /// What [`declarations`] collects: the declarations and the end of
    /// every Parser node, for the comment association.
    pub struct Declarations {
        pub list: Vec<Declaration>,
        /// Sorted.
        ends: Vec<usize>,
    }

    /// Every call `matches` accepts whose first Parser argument is a `str`,
    /// in Parser's search order.
    pub fn declarations(
        file: &FileContext<'_>,
        matches: impl Fn(&CallNode<'_>) -> bool,
    ) -> Declarations {
        let mut w = Walker {
            source: file.source,
            path: file.path.as_os_str().as_encoded_bytes(),
            matches,
            ends: vec![],
            ancestors: vec![],
            pushed: vec![],
            list: vec![],
        };
        w.visit(&file.parse.node());
        let mut ends = w.ends;
        ends.sort_unstable();
        Declarations { list: w.list, ends }
    }

    /// The `str_content` of `node` if it is a Parser `str`: a `StringNode`
    /// Parser does not split into a `dstr` (a literal spanning lines, or a
    /// heredoc whose body is not exactly one line), or `__FILE__` (the
    /// buffer name, `path`).
    pub fn parser_str(
        source: &crate::source::SourceFile,
        node: &Node<'_>,
        path: &[u8],
    ) -> Option<Vec<u8>> {
        let src: &[u8] = &source.raw;
        if node.as_source_file_node().is_some() {
            return Some(path.to_vec());
        }
        let s = node.as_string_node()?;
        if let Some(opening) = s.opening_loc() {
            let o = opening.as_slice();
            let content = s.content_loc();
            let (b, e) = (content.start() as usize, content.end() as usize);
            let heredoc = o.starts_with(b"<<");
            if heredoc && b == e {
                return None;
            }
            let interpolating = if heredoc {
                !o.contains(&b'\'')
            } else {
                o == b"\""
                    || o.starts_with(b"%Q")
                    || (o.len() == 2 && o[0] == b'%' && !o[1].is_ascii_alphanumeric())
            };
            if line_chunks(src, b, e, interpolating).len() > 1 {
                return None;
            }
        }
        Some(crate::cops::bundler_gem_comment::gem_declaration::utf8_value(source, &s))
    }

    struct Walker<'a, F> {
        source: &'a crate::source::SourceFile,
        path: &'a [u8],
        matches: F,
        ends: Vec<usize>,
        /// Running maximum of non-`begin` ancestor starts, one per pushed node.
        ancestors: Vec<usize>,
        /// Per entered node: whether it pushed onto `ancestors`.
        pushed: Vec<bool>,
        list: Vec<Declaration>,
    }

    impl<F> Walker<'_, F> {
        fn push_ancestor(&mut self, begin: usize) {
            let top = self.ancestors.last().copied().unwrap_or(0);
            self.ancestors.push(top.max(begin));
        }

        fn enter(&mut self, node: &Node<'_>) {
            let loc = node.location();
            let (begin, end) = (loc.start() as usize, loc.end() as usize);
            let no_end = node.as_numbered_parameters_node().is_some()
                || node.as_it_parameters_node().is_some()
                || node.as_implicit_rest_node().is_some();
            if !no_end {
                self.ends.push(end);
            }
            if let Some(d) = node.as_def_node()
                && let Some(r) = d.rparen_loc()
            {
                self.ends.push(r.end() as usize);
            }
            // Prism nodes that are no Parser node, or a Parser `begin`.
            let skip = node.as_program_node().is_some()
                || node.as_statements_node().is_some()
                || node.as_arguments_node().is_some()
                || node.as_parentheses_node().is_some()
                || node.as_embedded_statements_node().is_some()
                || node.as_block_node().is_some()
                || node.as_else_node().is_some()
                || node.as_ensure_node().is_some()
                || node.as_parameters_node().is_some()
                || node
                    .as_begin_node()
                    .is_some_and(|b| b.begin_keyword_loc().is_none());
            if skip {
                self.pushed.push(false);
            } else {
                self.push_ancestor(begin);
                self.pushed.push(true);
            }
        }

        fn leave(&mut self) {
            if self.pushed.pop() == Some(true) {
                self.ancestors.pop();
            }
        }
    }

    impl<'pr, F: Fn(&CallNode<'_>) -> bool> Visit<'pr> for Walker<'_, F> {
        fn visit_branch_node_enter(&mut self, node: Node<'pr>) {
            self.enter(&node);
        }

        fn visit_branch_node_leave(&mut self) {
            self.leave();
        }

        fn visit_leaf_node_enter(&mut self, node: Node<'pr>) {
            self.enter(&node);
        }

        fn visit_leaf_node_leave(&mut self) {
            self.leave();
        }

        fn visit_call_node(&mut self, node: &CallNode<'pr>) {
            let block = crate::cops::util::literal_block(node).is_some();
            let (begin, end) = send_range(node);
            if block {
                self.ends.push(end);
            }
            if (self.matches)(node) {
                let args: Vec<Node<'pr>> = node
                    .arguments()
                    .map(|a| a.arguments().iter().collect())
                    .unwrap_or_default();
                if let Some(first) = args.first()
                    && let Some(name) = parser_str(self.source, first, self.path)
                {
                    let mut args_end = args
                        .iter()
                        .map(|a| a.location().end() as usize)
                        .max()
                        .unwrap_or(end);
                    if let Some(b) = node.block()
                        && b.as_block_argument_node().is_some()
                    {
                        args_end = args_end.max(b.location().end() as usize);
                    }
                    // `ancestors` ends with this call itself.
                    let n = self.ancestors.len();
                    let ancestor_begin = (n >= 2).then(|| self.ancestors[n - 2]);
                    self.list.push(Declaration {
                        begin,
                        end,
                        name,
                        method: node.name().as_slice().to_vec(),
                        args_end,
                        block,
                        ancestor_begin,
                    });
                }
            }
            ruby_prism::visit_call_node(self, node);
        }

        fn visit_begin_node(&mut self, node: &BeginNode<'pr>) {
            // Parser's `rescue`/`ensure` node starts at the body.
            let wrapped = node.rescue_clause().is_some() || node.ensure_clause().is_some();
            if let Some(s) = node.statements() {
                if wrapped {
                    self.push_ancestor(s.location().start() as usize);
                }
                self.visit_statements_node(&s);
                if wrapped {
                    self.ancestors.pop();
                }
            }
            if let Some(r) = node.rescue_clause() {
                self.visit_rescue_node(&r);
            }
            if let Some(e) = node.else_clause() {
                self.visit_else_node(&e);
            }
            if let Some(e) = node.ensure_clause() {
                self.visit_ensure_node(&e);
            }
        }
    }

    /// Parser's `MAGIC_COMMENT_RE`.
    fn magic_re() -> &'static onig::Regex {
        static C: OnceLock<onig::Regex> = OnceLock::new();
        C.get_or_init(|| {
            crate::config::regex::compile(
                r"^#\s*(-\*-|)\s*(frozen_string_literal|warn_indent|warn_past_scope):.*\1$",
                0,
            )
            .expect("built-in regexp")
        })
    }

    /// Parser's `Buffer::ENCODING_RE`.
    fn encoding_re() -> &'static onig::Regex {
        static C: OnceLock<onig::Regex> = OnceLock::new();
        C.get_or_init(|| {
            crate::config::regex::compile(
                r"[\s#](en)?coding\s*[:=]\s*((utf8-mac)|([A-Za-z0-9_-]+?)(-unix|-dos|-mac)|([A-Za-z0-9_-]+))",
                0,
            )
            .expect("built-in regexp")
        })
    }

    /// The comments the associator considers: (start, end), in order.
    fn associable_comments(file: &FileContext<'_>) -> Vec<(usize, usize)> {
        let src = &file.source.raw;
        let all: Vec<(usize, usize)> = file
            .parse
            .comments()
            .map(|c| {
                let l = c.location();
                (l.start() as usize, l.end() as usize)
            })
            .collect();
        let text = |i: usize| {
            all.get(i).map(|&(s, e)| {
                let t = &src[s..e];
                String::from_utf8_lossy(t.strip_suffix(b"\r").unwrap_or(t)).into_owned()
            })
        };
        let mut skip = 0;
        if text(skip).is_some_and(|t| t.starts_with("#!")) {
            skip += 1;
        }
        if text(skip).is_some_and(|t| magic_re().find(&t).is_some()) {
            skip += 1;
        }
        if text(skip).is_some_and(|t| encoding_re().find(&t).is_some()) {
            skip += 1;
        }
        all[skip.min(all.len())..].to_vec()
    }

    struct Assoc<'a, 'f> {
        file: &'a FileContext<'f>,
        comments: Vec<(usize, usize)>,
        ends: &'a [usize],
    }

    impl Assoc<'_, '_> {
        fn line(&self, pos: usize) -> usize {
            self.file.source.line_index().line_of(pos)
        }

        /// Start of the first comment associated with `d`, if any.
        fn first_comment(&self, d: &Declaration) -> Option<usize> {
            // Leading comments.
            let hi = self.comments.partition_point(|c| c.1 <= d.begin);
            let i = self.ends.partition_point(|&e| e <= d.begin);
            let prev_end = i.checked_sub(1).map(|i| self.ends[i]);
            let mut low = prev_end;
            let ancestor = if d.block {
                Some(d.begin)
            } else {
                d.ancestor_begin
            };
            if let Some(a) = ancestor {
                low = Some(low.map_or(a, |l| l.max(a)));
            }
            let lo = low.map_or(0, |l| self.comments.partition_point(|c| c.1 <= l));
            let prev_line = prev_end.map(|p| self.line(p));
            if let Some(c) = self.comments[lo..hi.max(lo)]
                .iter()
                .find(|c| Some(self.line(c.0)) != prev_line)
            {
                return Some(c.0);
            }
            // Trailing comments.
            let args_line = self.line(d.args_end);
            let last_line = self.line(d.end);
            let from = self.comments.partition_point(|c| c.0 < d.args_end);
            self.comments[from..]
                .iter()
                .take_while(|c| c.1 <= d.end || self.line(c.0) <= last_line)
                .find(|c| {
                    let l = self.line(c.0);
                    l != args_line && (c.1 <= d.end || l == last_line)
                })
                .map(|c| c.0)
        }
    }

    /// Ruby's `String#tr('-_', '')` (unless `consider_punctuation`) and
    /// `#downcase` of a gem name; `Err` with the `ArgumentError` message
    /// for an invalid UTF-8 name.
    fn canonical_name(
        file: &FileContext<'_>,
        name: &[u8],
        consider_punctuation: bool,
    ) -> Result<Vec<u8>, &'static str> {
        let stripped: Vec<u8> = if consider_punctuation {
            name.to_vec()
        } else {
            name.iter()
                .copied()
                .filter(|&b| b != b'-' && b != b'_')
                .collect()
        };
        if stripped.is_ascii() || file.source.encoding().is_binary() {
            return Ok(stripped.to_ascii_lowercase());
        }
        if !file.source.encoding().name.eq_ignore_ascii_case("UTF-8") {
            // Names are UTF-8 already (`utf8_value`): Parser's buffer
            // re-encodes the source to UTF-8 first.
            let s = String::from_utf8_lossy(&stripped);
            return Ok(s
                .chars()
                .flat_map(char::to_lowercase)
                .collect::<String>()
                .into_bytes());
        }
        let s = std::str::from_utf8(&stripped).map_err(|_| {
            if consider_punctuation {
                "input string invalid"
            } else {
                "invalid byte sequence in UTF-8"
            }
        })?;
        // `String#downcase`: full case mapping, no context (no final sigma).
        Ok(s.chars()
            .flat_map(char::to_lowercase)
            .collect::<String>()
            .into_bytes())
    }

    /// Upstream's `on_new_investigation` loop over `decls`; see the module
    /// docs. `message(previous, current)` formats the cop's `MSG`;
    /// `same_group(previous, current)` is checked last.
    pub fn check(
        file: &FileContext<'_>,
        decls: &Declarations,
        opts: &Options,
        cop: &'static str,
        message: impl Fn(&str, &str) -> String,
        same_group: impl Fn(&Declaration, &Declaration) -> bool,
    ) -> Vec<Offense> {
        let mut offenses = vec![];
        if decls.list.len() < 2 {
            return offenses;
        }
        let assoc = (!opts.comments_as_separators).then(|| Assoc {
            file,
            comments: associable_comments(file),
            ends: &decls.ends,
        });
        let idx = file.source.line_index();
        // `get_source_range(node, ...).begin_pos`.
        let source_begin = |d: &Declaration| {
            assoc
                .as_ref()
                .and_then(|a| a.first_comment(d))
                .unwrap_or(d.begin)
        };
        for pair in decls.list.windows(2) {
            let (previous, current) = (&pair[0], &pair[1]);
            let first_line = idx.line_of(source_begin(current));
            if idx.line_of(previous.end) + 1 != first_line {
                continue;
            }
            let out_of_order = canonical_name(file, &current.name, opts.consider_punctuation)
                .and_then(|c| {
                    canonical_name(file, &previous.name, opts.consider_punctuation).map(|p| c < p)
                });
            match out_of_order {
                Ok(false) => continue,
                Ok(true) => {}
                Err(msg) => {
                    file.cop_error(crate::cops::CopError {
                        cop,
                        line: None,
                        column: None,
                        class: "ArgumentError".into(),
                        message: msg.into(),
                    });
                    break;
                }
            }
            if !same_group(previous, current) {
                continue;
            }
            let text = |n: &[u8]| String::from_utf8_lossy(n).into_owned();
            let msg = message(&text(&current.name), &text(&previous.name));
            let corrector = correct(file, current, previous, &source_begin);
            offenses.push(Offense {
                cop_name: cop.to_string(),
                severity: Severity::Convention,
                message: msg,
                begin: current.begin,
                end: current.end,
                correctable: true,
                corrector,
                ..Default::default()
            });
        }
        offenses
    }

    /// `OrderedGemCorrector.correct`.
    fn correct(
        file: &FileContext<'_>,
        node: &Declaration,
        previous: &Declaration,
        source_begin: &impl Fn(&Declaration) -> usize,
    ) -> Option<Corrector> {
        let src = file.source;
        let idx = src.line_index();
        // `declaration_with_comment`.
        let range = |d: &Declaration| {
            let begin = idx.line_start(idx.line_of(source_begin(d)));
            let end_line = idx.line_of(d.end);
            let end = if end_line + 1 < idx.line_count() {
                idx.line_start(end_line + 1)
            } else {
                src.raw.len()
            };
            (begin, end.min(src.raw.len()))
        };
        let text = |r: (usize, usize)| {
            let mut out = vec![];
            src.buffer_bytes(r.0, r.1, &mut out);
            out
        };
        let current_range = range(node);
        let previous_range = range(previous);
        let current_source = text(current_range);
        let mut c = Corrector::new(src.raw.len());
        let r = if current_source.ends_with(b"\n") {
            // `Corrector#swap(current_range, previous_range)`.
            let (r1, r2) = (current_range, previous_range);
            if r1.1 == r2.0 {
                c.insert_before(r1.0, r1.1, text(r2))
                    .and_then(|_| c.remove(r2.0, r2.1))
            } else if r2.1 == r1.0 {
                c.insert_before(r2.0, r2.1, current_source)
                    .and_then(|_| c.remove(r1.0, r1.1))
            } else {
                c.replace(r1.0, r1.1, text(r2))
                    .and_then(|_| c.replace(r2.0, r2.1, current_source))
            }
        } else {
            let mut t = current_source;
            t.push(b'\n');
            c.insert_before(previous_range.0, previous_range.1, t)
                .and_then(|_| c.remove(current_range.0, current_range.1))
        };
        r.ok().map(|_| c)
    }
}
