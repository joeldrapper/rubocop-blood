//! `Style/FormatStringToken`, matched directly on Prism's AST.
//!
//! Upstream (rubocop 1.92.3) runs `on_str` on every Parser `str` node, so
//! most of the work here is reconstructing which byte ranges Parser makes
//! `str` nodes of, and what their Parser ancestors are:
//!
//! * A `'`/`"` (or `%q`/`%Q`/`%()`) literal whose content spans several
//!   physical lines is a `dstr` with one `str` child per line (no `begin`);
//!   a trailing empty line does not count, and a `\`-newline continuation
//!   joins lines in an interpolating literal only. Prism has one
//!   `StringNode`. The same holds for heredoc bodies (each line, indentation
//!   included, is a child `str`; a one-line body is a `str` whose contents
//!   are the heredoc body), for the text between interpolations of an
//!   `InterpolatedStringNode` (Prism's text parts are merged when adjacent,
//!   then split again at Parser's line boundaries), and for multi-line
//!   symbols (`:"a\nb"` is a `dsym` of `str`s). `%w`/`%W` words never split.
//! * `str_contents`: a `str` with `loc.begin` is scanned without its first
//!   and last character (so `%q(` leaves `q(` in), a heredoc `str` on its
//!   body, any other `str` on its whole range. `?x` literals scan nothing.
//! * `each_ancestor(:xstr, :regexp)`: nothing below a regexp or backtick
//!   literal (interpolations included) is looked at.
//! * `each_ancestor(:send).first`: the innermost Parser `send` (not
//!   `csend`). A call's literal block is not inside the `send`; its
//!   receiver, arguments and block pass are. `a.b ||= x`/`a[i] += x` have a
//!   `send` (`b`/`[]`) around the receiver and index only; `a.b, c = ...`
//!   targets are `b=`/`[]=` sends; `/(?<x>)/ =~ y` is `match_with_lvasgn`.
//! * `format_string_in_typical_context?`: the node is the first argument of
//!   a `format`/`sprintf`/`printf` `send`, or the receiver of a `%` `send`
//!   with one Parser argument (a block pass counts). It is asked of the
//!   `str` itself for `allowed_string?`, and of any `dstr` ancestor (however
//!   far up) for whether a correction is offered.
//!
//! Upstream quirks kept: a correction drops the precision's `.`
//! (`%<a>.2f` becomes `%2{a}`), a token whose width interpolation holds a
//! `<` counts as annotated, and the `node.value.include?('%')` guard uses
//! the unescaped value (`"\x25"` passes, `"\M-%s"` does not).

use crate::cops::mixins::allowed_methods::AllowedMethods;
use crate::offense::{Edit, Offense, Severity};
use format_string::{FormatString, Style};
use ruby_prism::{
    CallAndWriteNode, CallNode, CallOperatorWriteNode, CallOrWriteNode, CallTargetNode,
    IndexAndWriteNode, IndexOperatorWriteNode, IndexOrWriteNode, IndexTargetNode,
    InterpolatedMatchLastLineNode, InterpolatedRegularExpressionNode, InterpolatedStringNode,
    InterpolatedSymbolNode, InterpolatedXStringNode, Location, MatchLastLineNode, MatchWriteNode,
    Node, NodeList, RegularExpressionNode, SourceFileNode, StringNode, SymbolNode, Visit,
    XStringNode,
};
use std::collections::HashSet;

pub const COP_NAME: &str = "Style/FormatStringToken";

pub const COP: super::Cop = super::Cop {
    status: super::Status::Verified,
    native: Some(&FormatStringToken),
    notes: "verified 2026-12-05, 0 diffs: offenses + -a/-A on repos, spec suite (mini corpus \
            for -a/-A), styles x Mode x MaxUnannotated 0/1/100 x AllowedMethods/Patterns, \
            Ruby 2.7/3.4/Prism, heredocs/dstr/CRLF/Shift_JIS/binary/__END__; \
            `pub mod format_string` ports `Utils::FormatString`",
};

/// The native-cop hook ([`super::NativeCop`]).
pub struct FormatStringToken;

#[derive(Debug, Clone)]
pub struct Config {
    pub style: Style,
    pub max_unannotated: i64,
    pub conservative: bool,
    pub allowed: AllowedMethods,
}

impl super::NativeCop for FormatStringToken {
    fn name(&self) -> &'static str {
        COP_NAME
    }

    fn configure(
        &self,
        cop_config: &crate::config::CopConfig,
        _config: &crate::config::Config,
    ) -> Result<Box<dyn super::ConfiguredCop>, String> {
        use crate::config::Value;
        let sym = |v: &Value| match v {
            Value::Str(s) | Value::Sym(s) => Some(s.clone()),
            _ => None,
        };
        let style = cop_config
            .get("EnforcedStyle")
            .and_then(sym)
            .ok_or("EnforcedStyle is not a string")?;
        let supported = match cop_config.get("SupportedStyles") {
            Some(Value::Array(a)) => a.iter().filter_map(sym).collect::<Vec<_>>(),
            _ => return Err("SupportedStyles is not an array".into()),
        };
        if !supported.contains(&style) {
            return Err(format!("Unknown style {style} selected!"));
        }
        let style = match style.as_str() {
            "annotated" => Style::Annotated,
            "template" => Style::Template,
            "unannotated" => Style::Unannotated,
            other => return Err(format!("unsupported EnforcedStyle {other}")),
        };
        // `detections.size <= nil` and the like raise upstream.
        let max_unannotated = cop_config
            .int("MaxUnannotatedPlaceholdersAllowed")
            .ok_or("MaxUnannotatedPlaceholdersAllowed is not an integer")?;
        // `cop_config.fetch('Mode', :aggressive).to_sym`.
        let conservative = match cop_config.get("Mode") {
            None => false,
            Some(Value::Str(s)) | Some(Value::Sym(s)) => s == "conservative",
            Some(other) => return Err(format!("Mode {} has no to_sym", other.inspect())),
        };
        Ok(Box::new(Config {
            style,
            max_unannotated,
            conservative,
            allowed: AllowedMethods::from_config(cop_config)?,
        }))
    }

    fn native_autocorrect(&self) -> bool {
        true
    }
}

impl super::ConfiguredCop for Config {
    fn investigate(&self, file: &super::FileContext<'_>) -> Vec<Offense> {
        check(&file.source.raw, &file.parse.node(), self)
    }
}

/// Runs the cop over one parsed file.
pub fn check(src: &[u8], root: &Node<'_>, cfg: &Config) -> Vec<Offense> {
    // Every offense is a format sequence scanned from the source text, and
    // every sequence starts with a `%`: a file without one has none (this
    // cop keeps its own walk, whose send and dstr context is intricate).
    if !src.contains(&b'%') {
        return vec![];
    }
    let mut v = Checker {
        src,
        cfg,
        send: None,
        dstr_context: false,
        typical: HashSet::new(),
        offenses: vec![],
        seen: HashSet::new(),
    };
    v.visit(root);
    v.offenses
}

fn range(loc: &Location<'_>) -> (usize, usize) {
    (loc.start() as usize, loc.end() as usize)
}

/// Whether a literal opening (`"`, `%q(`, `<<~'EOS'`, `:"`, ...) is an
/// interpolating one, as far as `\`-newline continuations go.
fn interpolating(opening: &[u8]) -> bool {
    if opening.starts_with(b"<<") {
        return !opening.contains(&b'\'');
    }
    !(opening.starts_with(b"'")
        || opening.starts_with(b":'")
        || opening.starts_with(b"%q")
        || opening.starts_with(b"%w")
        || opening.starts_with(b"%i")
        || opening.starts_with(b"%s"))
}

/// Parser's `str` ranges for literal text `begin..end`: one per physical
/// line, each ending after its newline (an empty last line is no `str`).
/// An escaped newline does not end a line in an interpolating literal.
fn split_lines(src: &[u8], begin: usize, end: usize, interp: bool) -> Vec<(usize, usize)> {
    let mut out = vec![];
    let mut start = begin;
    for j in begin..end {
        if src[j] != b'\n' {
            continue;
        }
        if interp {
            let mut k = j;
            if k > begin && src[k - 1] == b'\r' {
                k -= 1;
            }
            let backslashes = src[begin..k]
                .iter()
                .rev()
                .take_while(|&&b| b == b'\\')
                .count();
            if backslashes % 2 == 1 {
                continue;
            }
        }
        out.push((start, j + 1));
        start = j + 1;
    }
    if start < end {
        out.push((start, end));
    }
    out
}

/// Whether the value of literal text `seg` (an interpolating literal's when
/// `interp`) contains a `%`.
fn value_has_percent(seg: &[u8], interp: bool) -> bool {
    if !interp {
        return seg.contains(&b'%');
    }
    let mut found = false;
    let mut i = 0;
    while i < seg.len() {
        match seg[i] {
            b'%' => return true,
            b'\\' => i = skip_escape(seg, i + 1, &mut found),
            _ => i += 1,
        }
        if found {
            return true;
        }
    }
    false
}

/// Skips the escape whose character (after the `\`) is at `j`, setting
/// `found` when it stands for a `%`. Returns the index after it.
fn skip_escape(s: &[u8], j: usize, found: &mut bool) -> usize {
    let Some(&c) = s.get(j) else {
        return j;
    };
    let hex = |b: u8| (b as char).to_digit(16);
    match c {
        b'x' => {
            let mut v = 0;
            let mut k = j + 1;
            while k < s.len() && k < j + 3 {
                match hex(s[k]) {
                    Some(d) => v = v * 16 + d,
                    None => break,
                }
                k += 1;
            }
            if k > j + 1 && v == 0x25 {
                *found = true;
            }
            k
        }
        b'0'..=b'7' => {
            let mut v = 0;
            let mut k = j;
            while k < s.len() && k < j + 3 && (b'0'..=b'7').contains(&s[k]) {
                v = v * 8 + (s[k] - b'0') as u32;
                k += 1;
            }
            if v & 0xff == 0x25 {
                *found = true;
            }
            k
        }
        b'u' => {
            if s.get(j + 1) == Some(&b'{') {
                let mut k = j + 2;
                while k < s.len() && s[k] != b'}' {
                    let st = k;
                    let mut v = 0;
                    while k < s.len() && hex(s[k]).is_some() {
                        v = v * 16 + hex(s[k]).unwrap();
                        k += 1;
                    }
                    if k > st && v == 0x25 {
                        *found = true;
                    }
                    if k == st {
                        k += 1;
                    }
                }
                k + 1
            } else {
                let mut v = 0;
                let mut k = j + 1;
                while k < s.len() && k < j + 5 && hex(s[k]).is_some() {
                    v = v * 16 + hex(s[k]).unwrap();
                    k += 1;
                }
                if k == j + 5 && v == 0x25 {
                    *found = true;
                }
                k
            }
        }
        // Control and meta characters never stand for `%`.
        b'c' | b'C' | b'M' => {
            let mut k = j + 1;
            if c != b'c' && s.get(k) == Some(&b'-') {
                k += 1;
            }
            match s.get(k) {
                Some(b'\\') => {
                    let mut ignored = false;
                    skip_escape(s, k + 1, &mut ignored)
                }
                Some(_) => k + 1,
                None => k,
            }
        }
        b'%' => {
            *found = true;
            j + 1
        }
        _ => j + 1,
    }
}

/// A Parser `str` node, as `on_str` sees it.
struct Str {
    /// `str_contents(node.loc)`.
    contents: (usize, usize),
    /// `node.value.include?('%')`.
    has_percent: bool,
    /// `format_string_in_typical_context?(node)`.
    typical: bool,
}

struct Checker<'a> {
    src: &'a [u8],
    cfg: &'a Config,
    /// The method name of the innermost Parser `send` ancestor.
    send: Option<Vec<u8>>,
    /// Whether a `dstr` ancestor is in a typical format context.
    dstr_context: bool,
    /// Ranges of nodes that are in a typical format context.
    typical: HashSet<(usize, usize)>,
    offenses: Vec<Offense>,
    seen: HashSet<(usize, usize)>,
}

const MESSAGE_ANNOTATED: &str = "annotated tokens (like `%<foo>s`)";
const MESSAGE_TEMPLATE: &str = "template tokens (like `%{foo}`)";
const MESSAGE_UNANNOTATED: &str = "unannotated tokens (like `%s`)";

fn message_text(style: Style) -> &'static str {
    match style {
        Style::Annotated => MESSAGE_ANNOTATED,
        Style::Template => MESSAGE_TEMPLATE,
        Style::Unannotated => MESSAGE_UNANNOTATED,
    }
}

impl<'a> Checker<'a> {
    fn is_typical(&self, loc: &Location<'_>) -> bool {
        self.typical.contains(&range(loc))
    }

    fn correctable_sequence(&self, ty: Option<u8>) -> bool {
        ty == Some(b's') || matches!(self.cfg.style, Style::Annotated | Style::Unannotated)
    }

    fn on_str(&mut self, node: Str) {
        if !node.has_percent {
            return;
        }
        if let Some(name) = &self.send {
            let name = String::from_utf8_lossy(name);
            if self.cfg.allowed.allowed(&name) {
                return;
            }
        }
        let (c0, c1) = node.contents;
        let format_string = FormatString::new(&self.src[c0..c1]);
        let detections: Vec<_> = format_string
            .format_sequences()
            .iter()
            .filter(|s| !s.is_percent())
            .filter(|s| {
                !((s.style() == Style::Unannotated || self.cfg.conservative) && !node.typical)
            })
            .collect();
        if detections.is_empty() {
            return;
        }
        // `allowed_unannotated?`
        if detections.iter().all(|s| s.style() == Style::Unannotated) {
            if (detections.len() as i64) <= self.cfg.max_unannotated {
                return;
            }
            if detections
                .iter()
                .any(|s| !self.correctable_sequence(s.type_byte()))
            {
                return;
            }
        }
        let context = node.typical || self.dstr_context;
        for seq in detections {
            let detected = seq.style();
            if detected == self.cfg.style || !self.correctable_sequence(seq.type_byte()) {
                continue;
            }
            let begin = c0 + seq.begin_pos;
            let end = c0 + seq.end_pos;
            if !self.seen.insert((begin, end)) {
                continue;
            }
            let message = format!(
                "Prefer {} over {}.",
                message_text(self.cfg.style),
                message_text(detected)
            );
            let edits = if context {
                self.correction(seq).map(|replacement| {
                    vec![Edit {
                        begin,
                        end,
                        replacement,
                        replacement_json: None,
                    }]
                })
            } else {
                None
            };
            self.offenses.push(crate::cops::util::offense(
                COP_NAME,
                Severity::Convention,
                message,
                begin,
                end,
                edits,
            ));
        }
    }

    /// `autocorrect_sequence`'s replacement, if it makes one.
    fn correction(&self, seq: &format_string::FormatSequence) -> Option<Vec<u8>> {
        let name = seq.name.as_deref()?;
        let flags = &seq.flags;
        let width = seq.width.as_deref().unwrap_or_default();
        let precision = seq.precision.as_deref().unwrap_or_default();
        let ty: &[u8] = if seq.style() == Style::Template {
            b"s"
        } else {
            seq.ty.as_deref().unwrap_or_default()
        };
        let mut out = vec![b'%'];
        match self.cfg.style {
            Style::Unannotated => return None,
            Style::Annotated => {
                out.push(b'<');
                out.extend_from_slice(name);
                out.push(b'>');
                out.extend_from_slice(flags);
                out.extend_from_slice(width);
                out.extend_from_slice(precision);
                out.extend_from_slice(ty);
            }
            Style::Template => {
                out.extend_from_slice(flags);
                out.extend_from_slice(width);
                out.extend_from_slice(precision);
                out.push(b'{');
                out.extend_from_slice(name);
                out.push(b'}');
            }
        }
        Some(out)
    }

    /// Children `str`s of a Parser `dstr`/`dsym` made from literal text.
    fn text_strs(&mut self, segs: Vec<(usize, usize)>, interp: bool) {
        for (b, e) in segs {
            let has_percent = value_has_percent(&self.src[b..e], interp);
            self.on_str(Str {
                contents: (b, e),
                has_percent,
                typical: false,
            });
        }
    }

    /// The parts of an interpolated string or symbol: adjacent text parts
    /// are merged and split at Parser's line boundaries (unless `words`).
    fn visit_parts<'pr>(&mut self, parts: &NodeList<'pr>, interp: bool, words: bool) {
        let mut run: Option<(usize, usize)> = None;
        let mut run_parts: Vec<StringNode<'pr>> = vec![];
        for part in parts {
            if let Some(s) = part.as_string_node()
                && s.opening_loc().is_none()
            {
                let (b, e) = range(&s.location());
                run = match run {
                    Some((rb, re)) if re == b => Some((rb, e)),
                    Some(r) => {
                        self.flush_run(r, &run_parts, interp, words);
                        run_parts.clear();
                        Some((b, e))
                    }
                    None => Some((b, e)),
                };
                run_parts.push(s);
                continue;
            }
            if let Some(r) = run.take() {
                self.flush_run(r, &run_parts, interp, words);
                run_parts.clear();
            }
            self.visit(&part);
        }
        if let Some(r) = run {
            self.flush_run(r, &run_parts, interp, words);
        }
    }

    fn flush_run(
        &mut self,
        run: (usize, usize),
        parts: &[StringNode<'_>],
        interp: bool,
        words: bool,
    ) {
        let segs = if words {
            vec![run]
        } else {
            split_lines(self.src, run.0, run.1, interp)
        };
        for (b, e) in segs {
            // A segment that is exactly one Prism part has Prism's value.
            let has_percent = match parts.iter().find(|p| range(&p.location()) == (b, e)) {
                Some(p) => p.unescaped().contains(&b'%'),
                None => value_has_percent(&self.src[b..e], interp),
            };
            self.on_str(Str {
                contents: (b, e),
                has_percent,
                typical: false,
            });
        }
    }

    fn with_send<F: FnOnce(&mut Self)>(&mut self, name: Option<&[u8]>, f: F) {
        let saved = match name {
            Some(n) => self.send.replace(n.to_vec()),
            None => self.send.clone(),
        };
        f(self);
        self.send = saved;
    }
}

impl<'pr> Visit<'pr> for Checker<'_> {
    fn visit_string_node(&mut self, node: &StringNode<'pr>) {
        let loc = node.location();
        let Some(opening) = node.opening_loc() else {
            // A `%w`/`%W` word.
            self.on_str(Str {
                contents: range(&loc),
                has_percent: node.unescaped().contains(&b'%'),
                typical: self.is_typical(&loc),
            });
            return;
        };
        let opening = opening.as_slice();
        if opening.starts_with(b"?") {
            // `?x`: the contents (without the first and last character)
            // are empty.
            return;
        }
        let interp = interpolating(opening);
        let (cb, ce) = range(&node.content_loc());
        let segs = split_lines(self.src, cb, ce, interp);
        let typical = self.is_typical(&loc);
        if segs.len() <= 1 {
            let contents = if opening.starts_with(b"<<") {
                (cb, ce)
            } else {
                (loc.start() as usize + 1, loc.end() as usize - 1)
            };
            self.on_str(Str {
                contents,
                has_percent: node.unescaped().contains(&b'%'),
                typical,
            });
            return;
        }
        let saved = self.dstr_context;
        self.dstr_context |= typical;
        self.text_strs(segs, interp);
        self.dstr_context = saved;
    }

    fn visit_interpolated_string_node(&mut self, node: &InterpolatedStringNode<'pr>) {
        let loc = node.location();
        let opening = node.opening_loc().map(|o| o.as_slice());
        let words = opening.is_none();
        let interp = opening.is_none_or(interpolating);
        let typical = self.is_typical(&loc);
        if opening.is_some_and(|o| o.starts_with(b"<<")) {
            // A heredoc body of one Parser line (no interpolation) is a
            // `str` scanned on the heredoc body.
            let parts: Vec<StringNode<'pr>> = node
                .parts()
                .iter()
                .map_while(|p| p.as_string_node().filter(|s| s.opening_loc().is_none()))
                .collect();
            if parts.len() == node.parts().len() && !parts.is_empty() {
                let b = parts[0].location().start() as usize;
                let e = parts[parts.len() - 1].location().end() as usize;
                let contiguous = parts
                    .windows(2)
                    .all(|w| w[0].location().end() as usize == w[1].location().start() as usize);
                if contiguous && split_lines(self.src, b, e, interp).len() == 1 {
                    self.on_str(Str {
                        contents: (b, e),
                        has_percent: parts.iter().any(|p| p.unescaped().contains(&b'%')),
                        typical,
                    });
                    return;
                }
            }
        }
        let saved = self.dstr_context;
        self.dstr_context |= typical;
        self.visit_parts(&node.parts(), interp, words);
        self.dstr_context = saved;
    }

    fn visit_symbol_node(&mut self, node: &SymbolNode<'pr>) {
        let Some(opening) = node.opening_loc() else {
            return;
        };
        let interp = interpolating(opening.as_slice());
        let (cb, ce) = range(&node.content_loc());
        let segs = split_lines(self.src, cb, ce, interp);
        if segs.len() > 1 {
            // A `dsym` of `str`s.
            self.text_strs(segs, interp);
        }
    }

    fn visit_interpolated_symbol_node(&mut self, node: &InterpolatedSymbolNode<'pr>) {
        let opening = node.opening_loc().map(|o| o.as_slice());
        let words = opening.is_none();
        let interp = opening.is_none_or(interpolating);
        self.visit_parts(&node.parts(), interp, words);
    }

    // `__FILE__` is a `str` upstream skips.
    fn visit_source_file_node(&mut self, _node: &SourceFileNode<'pr>) {}

    // Nothing below a regexp or an xstr is checked.
    fn visit_regular_expression_node(&mut self, _node: &RegularExpressionNode<'pr>) {}
    fn visit_interpolated_regular_expression_node(
        &mut self,
        _node: &InterpolatedRegularExpressionNode<'pr>,
    ) {
    }
    fn visit_match_last_line_node(&mut self, _node: &MatchLastLineNode<'pr>) {}
    fn visit_interpolated_match_last_line_node(
        &mut self,
        _node: &InterpolatedMatchLastLineNode<'pr>,
    ) {
    }
    fn visit_x_string_node(&mut self, _node: &XStringNode<'pr>) {}
    fn visit_interpolated_x_string_node(&mut self, _node: &InterpolatedXStringNode<'pr>) {}

    fn visit_call_node(&mut self, node: &CallNode<'pr>) {
        let send = !node.is_safe_navigation();
        let name = node.name().as_slice();
        let block = node.block();
        let block_pass = block
            .as_ref()
            .filter(|b| b.as_block_argument_node().is_some());
        if send {
            if matches!(name, b"format" | b"sprintf" | b"printf")
                && let Some(first) = node.arguments().and_then(|a| a.arguments().iter().next())
            {
                self.typical.insert(range(&first.location()));
            }
            let argc = node.arguments().map_or(0, |a| a.arguments().len())
                + usize::from(block_pass.is_some());
            if name == b"%"
                && argc == 1
                && let Some(r) = node.receiver()
            {
                self.typical.insert(range(&r.location()));
            }
        }
        self.with_send(send.then_some(name), |v| {
            if let Some(r) = node.receiver() {
                v.visit(&r);
            }
            if let Some(a) = node.arguments() {
                v.visit_arguments_node(&a);
            }
            if let Some(b) = block_pass {
                v.visit(b);
            }
        });
        if let Some(b) = block.as_ref().filter(|b| b.as_block_node().is_some()) {
            self.visit(b);
        }
    }

    fn visit_call_operator_write_node(&mut self, node: &CallOperatorWriteNode<'pr>) {
        let name = node.read_name();
        self.with_send(
            (!node.is_safe_navigation()).then_some(name.as_slice()),
            |v| {
                if let Some(r) = node.receiver() {
                    v.visit(&r);
                }
            },
        );
        self.visit(&node.value());
    }

    fn visit_call_or_write_node(&mut self, node: &CallOrWriteNode<'pr>) {
        let name = node.read_name();
        self.with_send(
            (!node.is_safe_navigation()).then_some(name.as_slice()),
            |v| {
                if let Some(r) = node.receiver() {
                    v.visit(&r);
                }
            },
        );
        self.visit(&node.value());
    }

    fn visit_call_and_write_node(&mut self, node: &CallAndWriteNode<'pr>) {
        let name = node.read_name();
        self.with_send(
            (!node.is_safe_navigation()).then_some(name.as_slice()),
            |v| {
                if let Some(r) = node.receiver() {
                    v.visit(&r);
                }
            },
        );
        self.visit(&node.value());
    }

    fn visit_index_operator_write_node(&mut self, node: &IndexOperatorWriteNode<'pr>) {
        self.with_send((!node.is_safe_navigation()).then_some(b"[]"), |v| {
            if let Some(r) = node.receiver() {
                v.visit(&r);
            }
            if let Some(a) = node.arguments() {
                v.visit_arguments_node(&a);
            }
            if let Some(b) = node.block() {
                v.visit_block_argument_node(&b);
            }
        });
        self.visit(&node.value());
    }

    fn visit_index_or_write_node(&mut self, node: &IndexOrWriteNode<'pr>) {
        self.with_send((!node.is_safe_navigation()).then_some(b"[]"), |v| {
            if let Some(r) = node.receiver() {
                v.visit(&r);
            }
            if let Some(a) = node.arguments() {
                v.visit_arguments_node(&a);
            }
            if let Some(b) = node.block() {
                v.visit_block_argument_node(&b);
            }
        });
        self.visit(&node.value());
    }

    fn visit_index_and_write_node(&mut self, node: &IndexAndWriteNode<'pr>) {
        self.with_send((!node.is_safe_navigation()).then_some(b"[]"), |v| {
            if let Some(r) = node.receiver() {
                v.visit(&r);
            }
            if let Some(a) = node.arguments() {
                v.visit_arguments_node(&a);
            }
            if let Some(b) = node.block() {
                v.visit_block_argument_node(&b);
            }
        });
        self.visit(&node.value());
    }

    fn visit_call_target_node(&mut self, node: &CallTargetNode<'pr>) {
        let name = node.name();
        self.with_send(
            (!node.is_safe_navigation()).then_some(name.as_slice()),
            |v| {
                v.visit(&node.receiver());
            },
        );
    }

    fn visit_index_target_node(&mut self, node: &IndexTargetNode<'pr>) {
        self.with_send((!node.is_safe_navigation()).then_some(b"[]="), |v| {
            ruby_prism::visit_index_target_node(v, node);
        });
    }

    fn visit_match_write_node(&mut self, node: &MatchWriteNode<'pr>) {
        // `match_with_lvasgn`: no `send` around the regexp and the value.
        let call = node.call();
        if let Some(r) = call.receiver() {
            self.visit(&r);
        }
        if let Some(a) = call.arguments() {
            self.visit_arguments_node(&a);
        }
    }
}

/// `RuboCop::Cop::Utils::FormatString`: parses `Kernel#sprintf` format
/// strings, as the scan of its `SEQUENCE` regexp does (Onigmo's
/// backtracking order, duplicate named groups resolved as `MatchData#[]`
/// does: the last group of that name that took part in the match).
/// Offsets and texts are bytes of the string given.
#[allow(dead_code)] // shared with Style/FormatString, Lint/FormatParameterMismatch, ...
pub mod format_string {
    use std::collections::HashSet;

    #[derive(Debug, Clone, Copy, PartialEq, Eq)]
    pub enum Style {
        Annotated,
        Template,
        Unannotated,
    }

    /// `FormatString::FormatSequence`.
    #[derive(Debug, Clone, PartialEq, Eq)]
    pub struct FormatSequence {
        /// The matched text (`match[0]`).
        pub source: Vec<u8>,
        pub begin_pos: usize,
        pub end_pos: usize,
        /// `flags` and `more_flags`, concatenated.
        pub flags: Vec<u8>,
        pub width: Option<Vec<u8>>,
        /// Without its `.`.
        pub precision: Option<Vec<u8>>,
        pub name: Option<Vec<u8>>,
        /// `type` (`%` for `%%`; `None` for a template token).
        pub ty: Option<Vec<u8>>,
        pub arg_number: Option<Vec<u8>>,
    }

    impl FormatSequence {
        pub fn is_percent(&self) -> bool {
            self.ty.as_deref() == Some(b"%")
        }

        pub fn type_byte(&self) -> Option<u8> {
            self.ty.as_deref().and_then(|t| t.first().copied())
        }

        pub fn is_annotated(&self) -> bool {
            self.name.is_some() && self.source.contains(&b'<')
        }

        pub fn is_template(&self) -> bool {
            self.name.is_some() && self.source.contains(&b'{')
        }

        pub fn is_variable_width(&self) -> bool {
            self.width.as_ref().is_some_and(|w| w.starts_with(b"*"))
        }

        /// `variable_width_argument_number`.
        pub fn variable_width_argument_number(&self) -> Option<u64> {
            if !self.is_variable_width() {
                return None;
            }
            let w = self.width.as_deref().unwrap_or_default();
            if w == b"*" {
                return Some(1);
            }
            // `width.match(DIGIT_DOLLAR)['arg_number'].to_i`
            Some(digit_dollars(w).first().copied().unwrap_or(0))
        }

        /// Number of arguments required for the format sequence.
        pub fn arity(&self) -> usize {
            self.source.iter().filter(|&&b| b == b'*').count() + 1
        }

        /// `max_digit_dollar_num`: the largest `N` of the `N$`s in the
        /// sequence's source.
        pub fn max_digit_dollar_num(&self) -> Option<u64> {
            digit_dollars(&self.source).into_iter().max()
        }

        pub fn style(&self) -> Style {
            if self.is_annotated() {
                Style::Annotated
            } else if self.is_template() {
                Style::Template
            } else {
                Style::Unannotated
            }
        }
    }

    /// The numbers of `str.scan(/(\d+)\$/)`, as `to_i` reads them
    /// (saturating).
    fn digit_dollars(s: &[u8]) -> Vec<u64> {
        let mut out = vec![];
        let mut i = 0;
        while i < s.len() {
            let d = digits(s, i);
            if d > 0 && s.get(i + d) == Some(&b'$') {
                let n = s[i..i + d].iter().fold(0u64, |acc, &b| {
                    acc.saturating_mul(10).saturating_add((b - b'0') as u64)
                });
                out.push(n);
                i += d + 1;
            } else {
                i += d.max(1);
            }
        }
        out
    }

    /// `FormatString`.
    pub struct FormatString {
        sequences: Vec<FormatSequence>,
    }

    impl FormatString {
        pub fn new(source: &[u8]) -> FormatString {
            FormatString {
                sequences: parse(source),
            }
        }

        pub fn format_sequences(&self) -> &[FormatSequence] {
            &self.sequences
        }

        pub fn is_valid(&self) -> bool {
            !self.mixed_formats()
        }

        pub fn named_interpolation(&self) -> bool {
            self.sequences.iter().any(|s| s.name.is_some())
        }

        pub fn max_digit_dollar_num(&self) -> Option<u64> {
            self.sequences
                .iter()
                .filter_map(FormatSequence::max_digit_dollar_num)
                .max()
        }

        fn mixed_formats(&self) -> bool {
            let mut kinds = HashSet::new();
            for seq in self.sequences.iter().filter(|s| !s.is_percent()) {
                kinds.insert(if seq.name.is_some() {
                    0
                } else if seq.max_digit_dollar_num().is_some() {
                    1
                } else {
                    2
                });
            }
            kinds.len() > 1
        }
    }

    /// Whether the whole of `s` is one format sequence
    /// (`/\A#{SEQUENCE}\z/`).
    pub fn is_sequence(s: &[u8]) -> bool {
        sequence_at(s, 0, &mut |e, _| e == s.len()).is_some()
    }

    type R = (usize, usize);

    /// The capture groups of `SEQUENCE` that the sequence reads.
    #[derive(Debug, Clone, Copy, Default)]
    struct Caps {
        flags_end: usize,
        width: Option<R>,
        precision: Option<R>,
        name: Option<R>,
        more_flags: Option<R>,
        ty: Option<R>,
        /// `arg_number` captured in `flags`, `more_flags`, `width` and
        /// `precision`; `match[:arg_number]` is the last of them that took
        /// part.
        an_flags: Option<R>,
        an_more: Option<R>,
        an_width: Option<R>,
        an_precision: Option<R>,
    }

    type K<'k> = &'k mut dyn FnMut(usize, Caps) -> bool;

    fn parse(s: &[u8]) -> Vec<FormatSequence> {
        let mut out = vec![];
        let mut i = 0;
        while i < s.len() {
            if s[i] == b'%'
                && let Some((end, caps)) = sequence_at(s, i, &mut |_, _| true)
            {
                out.push(sequence(s, i, end, caps));
                i = end;
                continue;
            }
            i += 1;
        }
        out
    }

    fn sequence(s: &[u8], begin: usize, end: usize, c: Caps) -> FormatSequence {
        let get = |r: Option<R>| r.map(|(b, e)| s[b..e].to_vec());
        // Empty for `%%`, whose `flags_end` is `begin + 1`.
        let mut flags = s[begin + 1..c.flags_end].to_vec();
        if let Some((b, e)) = c.more_flags {
            flags.extend_from_slice(&s[b..e]);
        }
        FormatSequence {
            source: s[begin..end].to_vec(),
            begin_pos: begin,
            end_pos: end,
            flags,
            width: get(c.width),
            precision: get(c.precision),
            name: get(c.name),
            ty: get(c.ty),
            arg_number: get(c.an_precision.or(c.an_width).or(c.an_more).or(c.an_flags)),
        }
    }

    fn digits(s: &[u8], p: usize) -> usize {
        s[p.min(s.len())..]
            .iter()
            .take_while(|b| b.is_ascii_digit())
            .count()
    }

    fn is_word(b: u8) -> bool {
        b.is_ascii_alphanumeric() || b == b'_'
    }

    /// The first match of `SEQUENCE` at `i` whose end `accept` takes.
    fn sequence_at(
        s: &[u8],
        i: usize,
        accept: &mut dyn FnMut(usize, &Caps) -> bool,
    ) -> Option<(usize, Caps)> {
        if s.get(i) != Some(&b'%') {
            return None;
        }
        let mut found = None;
        // `% (?<type>%)`
        if s.get(i + 1) == Some(&b'%') {
            let c = Caps {
                flags_end: i + 1,
                ty: Some((i + 1, i + 2)),
                ..Caps::default()
            };
            if accept(i + 2, &c) {
                return Some((i + 2, c));
            }
        }
        // `% (?<flags>FLAG*) (...)`
        let mut failed = HashSet::new();
        let mut k = |e: usize, c: Caps| {
            if accept(e, &c) {
                found = Some((e, c));
                true
            } else {
                false
            }
        };
        let ok = flag_star(
            s,
            i + 1,
            Caps::default(),
            false,
            &mut failed,
            &mut |p, mut c| {
                c.flags_end = p;
                body(s, p, c, &mut k)
            },
        );
        if ok { found } else { None }
    }

    /// `FLAG*` (greedy) from `p`; `more` says whether it is `more_flags`.
    /// `failed` remembers the positions from which the rest cannot match.
    fn flag_star(
        s: &[u8],
        p: usize,
        c: Caps,
        more: bool,
        failed: &mut HashSet<usize>,
        k: K<'_>,
    ) -> bool {
        if failed.contains(&p) {
            return false;
        }
        if p < s.len() && b" #0+-".contains(&s[p]) && flag_star(s, p + 1, c, more, failed, k) {
            return true;
        }
        let d = digits(s, p);
        if d > 0 && s.get(p + d) == Some(&b'$') {
            let mut c2 = c;
            if more {
                c2.an_more = Some((p, p + d));
            } else {
                c2.an_flags = Some((p, p + d));
            }
            if flag_star(s, p + d + 1, c2, more, failed, k) {
                return true;
            }
        }
        if k(p, c) {
            return true;
        }
        failed.insert(p);
        false
    }

    /// The alternatives after the flags.
    fn body(s: &[u8], p: usize, c: Caps, k: K<'_>) -> bool {
        let mut ty = |e: usize, mut c: Caps| -> bool {
            if e < s.len() && b"bBdiouxXeEfgGaAcps".contains(&s[e]) {
                c.ty = Some((e, e + 1));
                k(e + 1, c)
            } else {
                false
            }
        };
        // WIDTH? PRECISION? NAME? TYPE
        if opt_width(s, p, c, &mut |e, c| {
            opt_precision(s, e, c, &mut |e, c| opt_name(s, e, c, &mut ty))
        }) {
            return true;
        }
        // WIDTH? NAME PRECISION? TYPE
        if opt_width(s, p, c, &mut |e, c| {
            name(s, e, c, &mut |e, c| opt_precision(s, e, c, &mut ty))
        }) {
            return true;
        }
        // NAME (?<more_flags>FLAG*) WIDTH? PRECISION? TYPE
        if name(s, p, c, &mut |e, c| {
            let mut failed = HashSet::new();
            flag_star(s, e, c, true, &mut failed, &mut |e2, mut c| {
                c.more_flags = Some((e, e2));
                opt_width(s, e2, c, &mut |e, c| opt_precision(s, e, c, &mut ty))
            })
        }) {
            return true;
        }
        // WIDTH? PRECISION? TEMPLATE_NAME
        opt_width(s, p, c, &mut |e, c| {
            opt_precision(s, e, c, &mut |e, mut c| {
                // `(?<!\#)\{(?<name>\w+)\}`
                if (e > 0 && s[e - 1] == b'#') || s.get(e) != Some(&b'{') {
                    return false;
                }
                let n = s[e + 1..].iter().take_while(|&&b| is_word(b)).count();
                if n == 0 || s.get(e + 1 + n) != Some(&b'}') {
                    return false;
                }
                c.name = Some((e + 1, e + 1 + n));
                k(e + n + 2, c)
            })
        })
    }

    /// `NUMBER`: `\d+ | \*(?:\d+\$)? | \#\{.*?\}`, calling `k` with each end
    /// and its `arg_number` in Onigmo's order.
    fn number(s: &[u8], p: usize, k: &mut dyn FnMut(usize, Option<R>) -> bool) -> bool {
        let d = digits(s, p);
        for e in (p + 1..=p + d).rev() {
            if k(e, None) {
                return true;
            }
        }
        if s.get(p) == Some(&b'*') {
            let d = digits(s, p + 1);
            if d > 0 && s.get(p + 1 + d) == Some(&b'$') && k(p + d + 2, Some((p + 1, p + 1 + d))) {
                return true;
            }
            if k(p + 1, None) {
                return true;
            }
        }
        if s[p.min(s.len())..].starts_with(b"#{") {
            let mut j = p + 2;
            while j < s.len() && s[j] != b'\n' {
                if s[j] == b'}' && k(j + 1, None) {
                    return true;
                }
                j += 1;
            }
        }
        false
    }

    fn opt_width(s: &[u8], p: usize, c: Caps, k: K<'_>) -> bool {
        if number(s, p, &mut |e, an| {
            let mut c = c;
            c.width = Some((p, e));
            c.an_width = an;
            k(e, c)
        }) {
            return true;
        }
        k(p, c)
    }

    fn opt_precision(s: &[u8], p: usize, c: Caps, k: K<'_>) -> bool {
        if s.get(p) == Some(&b'.') {
            let q = p + 1;
            if number(s, q, &mut |e, an| {
                let mut c = c;
                c.precision = Some((q, e));
                c.an_precision = an;
                k(e, c)
            }) {
                return true;
            }
            let mut c2 = c;
            c2.precision = Some((q, q));
            if k(q, c2) {
                return true;
            }
        }
        k(p, c)
    }

    fn name(s: &[u8], p: usize, mut c: Caps, k: K<'_>) -> bool {
        if s.get(p) != Some(&b'<') {
            return false;
        }
        let n = s[p + 1..].iter().take_while(|&&b| is_word(b)).count();
        if n == 0 || s.get(p + 1 + n) != Some(&b'>') {
            return false;
        }
        c.name = Some((p + 1, p + 1 + n));
        k(p + n + 2, c)
    }

    fn opt_name(s: &[u8], p: usize, c: Caps, k: K<'_>) -> bool {
        name(s, p, c, k) || k(p, c)
    }
}

#[cfg(test)]
mod tests {
    use super::format_string::*;

    fn seqs(s: &str) -> Vec<String> {
        FormatString::new(s.as_bytes())
            .format_sequences()
            .iter()
            .map(|q| {
                let f = |v: &Option<Vec<u8>>| match v {
                    Some(v) => String::from_utf8_lossy(v).into_owned(),
                    None => "nil".into(),
                };
                format!(
                    "{}..{} {} f={} w={} p={} n={} t={} a={} {:?}",
                    q.begin_pos,
                    q.end_pos,
                    String::from_utf8_lossy(&q.source),
                    String::from_utf8_lossy(&q.flags),
                    f(&q.width),
                    f(&q.precision),
                    f(&q.name),
                    f(&q.ty),
                    f(&q.arg_number),
                    q.style()
                )
            })
            .collect()
    }

    #[test]
    fn fuzz_dump() {
        // FST_FUZZ=<in> writes `<in>.rust` with one line per input line.
        let Ok(path) = std::env::var("FST_FUZZ") else {
            return;
        };
        let input = std::fs::read_to_string(&path).unwrap();
        let mut out = String::new();
        for line in input.lines() {
            let line = line.replace("\\n", "\n");
            out.push_str(&seqs(&line).join(" | "));
            out.push('\n');
        }
        std::fs::write(format!("{path}.rust"), out).unwrap();
    }

    #[test]
    fn sequences() {
        assert_eq!(
            seqs("%<a>-10.2f %{b} %s %% %05d"),
            vec![
                "0..10 %<a>-10.2f f=- w=10 p=2 n=a t=f a=nil Annotated",
                "11..15 %{b} f= w=nil p=nil n=b t=nil a=nil Template",
                "16..18 %s f= w=nil p=nil n=nil t=s a=nil Unannotated",
                "19..21 %% f= w=nil p=nil n=nil t=% a=nil Unannotated",
                "22..26 %05d f=0 w=5 p=nil n=nil t=d a=nil Unannotated",
            ]
        );
        assert!(is_sequence(b"%-5s"));
        assert!(!is_sequence(b"%-5s "));
    }
}
