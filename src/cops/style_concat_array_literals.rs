//! `Style/ConcatArrayLiterals`, matched on Prism's AST.
//!
//! Upstream's `on_send`/`on_csend` for `concat` with arguments that are all
//! Parser `array`s: a Prism `CallNode` named `concat` whose arguments are all
//! `ArrayNode`s and that has no `&blk` (a Parser argument). The offense runs
//! from the selector to the end of the Parser `send` (without a literal
//! block). Percent literals (`%w`/`%i`/...) are arrays whose opening starts
//! with `%`; their elements are `str`/`sym` exactly when Prism gives
//! `StringNode`/`SymbolNode` (interpolated words are `dstr`/`dsym`, Prism's
//! `Interpolated*Node`), and `preferred_method` writes those as
//! `value.inspect`.
//!
//! The correction is built with the calls upstream's makes, in its order:
//! rebuilding the whole call (`replace`, skipped when a comment lies inside
//! it), or removing the brackets in place, with `insert_after` for the `)`
//! of a multi-line call without parentheses. `trailing_comma?` reads the
//! token after the last argument's `]` (`processed_source.tokens_within`).

use super::style_string_literals::ValueEncoding;
use super::util::ruby_inspect::{str_inspect, sym_inspect};
use super::util::send_range;
use crate::corrector::Corrector;
use crate::offense::{Offense, Severity};
use crate::source::Quote;
use ruby_prism::{ArrayNode, CallNode, Location, Node, Visit};

pub const COP_NAME: &str = "Style/ConcatArrayLiterals";

/// This cop's entry ([`super::Cop`]).
pub const COP: super::Cop = super::Cop {
    status: super::Status::Verified,
    native: Some(&ConcatArrayLiterals),
    notes: "zero diffs (offenses, -a, -A): spec corpus, 5 repos src/default (copdiff, difftest), \
            rubocop spec suite and its mini corpus; no options. Edge cases at Ruby 2.7 (Parser), \
            3.3 parser_whitequark and 3.4 (Prism), compared in the offenses/json/emacs/progress \
            formatters and by corrected file bytes: one/several literals, %w/%i/%W/%I with \
            interpolation and escapes, splats, nested, mixed args, &blk, &., no receiver, empty \
            arrays, multi-line with/without parens and trailing commas, comments inside, heredocs, \
            block/numblock/itblock, chained calls, directives, =begin, __END__, CRLF, BOM, \
            ISO-8859-1, Shift_JIS, US-ASCII, invalid UTF-8. Under `# encoding: binary` the message \
            is a `format`ted binary string (FORMATTED_BINARY) holding the raw source bytes, and \
            upstream's formatter crashes on it (emacs/progress `invalid byte sequence in UTF-8`, \
            json `partial character in source, but hit end`) match, exit 2 included",
};

pub struct ConcatArrayLiterals;

struct Configured;

impl super::NativeCop for ConcatArrayLiterals {
    fn name(&self) -> &'static str {
        COP_NAME
    }

    fn configure(
        &self,
        _cop_config: &crate::config::CopConfig,
        _config: &crate::config::Config,
    ) -> Result<Box<dyn super::ConfiguredCop>, String> {
        Ok(Box::new(Configured))
    }

    fn native_autocorrect(&self) -> bool {
        true
    }
}

impl super::ConfiguredCop for Configured {
    fn investigate(&self, file: &super::FileContext<'_>) -> Vec<Offense> {
        let mut v = Checker {
            file,
            src: &file.source.raw,
            enc: ValueEncoding::of(file.source),
            whitequark: file.config.parser_engine() == "parser_whitequark",
            offenses: vec![],
        };
        v.visit(&file.parse.node());
        v.offenses
    }
}

struct Checker<'a, 'f> {
    file: &'a super::FileContext<'f>,
    src: &'a [u8],
    enc: ValueEncoding<'a>,
    /// The Parser gem (target Ruby < 3.3): in a binary source a word with a
    /// `\u` escape is UTF-8, which Prism's translation does not reproduce.
    whitequark: bool,
    offenses: Vec<Offense>,
}

fn range(loc: &Location<'_>) -> (usize, usize) {
    (loc.start() as usize, loc.end() as usize)
}

fn percent_literal(array: &ArrayNode<'_>) -> bool {
    array
        .opening_loc()
        .is_some_and(|o| o.as_slice().starts_with(b"%"))
}

/// A percent literal element's value, and whether it is UTF-8 in a binary
/// source (a `\u` escape, under the Parser gem).
enum Value {
    Str(Vec<u8>, bool),
    Sym(Vec<u8>, bool),
    Other,
}

fn values_of(array: &ArrayNode<'_>, forced_utf8: bool) -> Vec<Value> {
    array
        .elements()
        .iter()
        .map(|e| {
            if let Some(s) = e.as_string_node() {
                Value::Str(
                    s.unescaped().to_vec(),
                    forced_utf8 && s.is_forced_utf8_encoding(),
                )
            } else if let Some(s) = e.as_symbol_node() {
                Value::Sym(
                    s.unescaped().to_vec(),
                    forced_utf8 && s.is_forced_utf8_encoding(),
                )
            } else {
                Value::Other
            }
        })
        .collect()
}

/// `/\A[\s,]*\]\z/`.
fn only_closing_bracket(s: &[u8]) -> bool {
    s.last() == Some(&b']')
        && s[..s.len() - 1]
            .iter()
            .all(|&b| matches!(b, b' ' | b'\t' | b'\n' | b'\x0b' | b'\x0c' | b'\r' | b','))
}

impl Checker<'_, '_> {
    fn check(&mut self, call: &CallNode<'_>) {
        let Some(args) = call.arguments() else {
            return;
        };
        if call
            .block()
            .is_some_and(|b| b.as_block_argument_node().is_some())
        {
            return;
        }
        let mut arrays = Vec::new();
        for arg in args.arguments().iter() {
            match arg.as_array_node() {
                Some(a) => arrays.push(a),
                None => return,
            }
        }
        if arrays.is_empty() {
            return;
        }
        let Some(selector) = call.message_loc() else {
            return;
        };
        let (_, send_end) = send_range(call);
        let begin = selector.start() as usize;
        // A binary source's bytes stay as they are (spelled), as in
        // upstream's binary `Range#source`.
        let current = self.file.source.exact_text(begin, send_end);

        let use_percent_literal = arrays.iter().any(percent_literal);
        let prefer = if use_percent_literal {
            let basic = arrays.iter().filter(|a| percent_literal(a)).all(|a| {
                a.elements()
                    .iter()
                    .all(|e| matches!(e, Node::StringNode { .. } | Node::SymbolNode { .. }))
            });
            basic.then(|| self.preferred_method(&arrays))
        } else {
            Some(self.preferred_method(&arrays))
        };
        let message = match &prefer {
            Some(p) => format!(
                "Use `{}` instead of `{current}`.",
                Quote::of_bytes(p, matches!(self.enc, ValueEncoding::Binary)).text
            ),
            None => format!(
                "Use `push` with elements as arguments without array brackets instead of `{current}`."
            ),
        };

        let corrector = if use_percent_literal {
            prefer.and_then(|p| self.rebuild_call(begin, send_end, p))
        } else if arrays.iter().any(|a| a.elements().is_empty()) {
            let p = self.preferred_method(&arrays);
            self.rebuild_call(begin, send_end, p)
        } else {
            self.remove_brackets(call, &arrays, send_end)
        };

        let message_state = self.file.source.formatted_state(&message);
        let mut o = super::util::offense(
            COP_NAME,
            Severity::Convention,
            message,
            begin,
            send_end,
            None,
        )
        .with_message_state(message_state);
        if let Some(c) = corrector.filter(|c| !c.is_empty()) {
            o.correctable = true;
            o.corrector = Some(c);
        }
        self.offenses.push(o);
    }

    /// `preferred_method(node)`: `push(...)` with every element, percent
    /// literal elements as `value.inspect`, others as their source.
    fn preferred_method(&self, arrays: &[ArrayNode<'_>]) -> Vec<u8> {
        let mut out = b"push(".to_vec();
        let mut first = true;
        for array in arrays {
            let values = if percent_literal(array) {
                self.percent_values(array)
            } else {
                vec![]
            };
            for (i, e) in array.elements().iter().enumerate() {
                if !first {
                    out.extend_from_slice(b", ");
                }
                first = false;
                let enc = |utf8: &bool| if *utf8 { ValueEncoding::Utf8 } else { self.enc };
                match values.get(i) {
                    Some(Value::Str(v, utf8)) => out.extend(str_inspect(v, enc(utf8))),
                    Some(Value::Sym(v, utf8)) => out.extend(sym_inspect(v, enc(utf8))),
                    _ => {
                        let (b, end) = range(&e.location());
                        self.file.source.buffer_bytes(b, end, &mut out);
                    }
                }
            }
        }
        out.push(b')');
        out
    }

    /// The `str`/`sym` values of a percent literal's elements, as upstream's
    /// strings hold them. RuboCop transcodes a source in another encoding to
    /// UTF-8 before parsing, so there the decoded literal is parsed again.
    fn percent_values(&self, array: &ArrayNode<'_>) -> Vec<Value> {
        let (b, e) = range(&array.location());
        if let ValueEncoding::Transcoded(source) = self.enc
            && !self.src[b..e].is_ascii()
        {
            let text = source.text(b, e).into_owned();
            let parse = ruby_prism::parse(text.as_bytes());
            let reparsed = parse
                .node()
                .as_program_node()
                .and_then(|p| p.statements().body().iter().next())
                .and_then(|n| n.as_array_node());
            return match reparsed {
                Some(a) => values_of(&a, false),
                None => vec![],
            };
        }
        let binary = matches!(self.enc, ValueEncoding::Binary);
        values_of(array, binary && self.whitequark)
    }

    /// `rebuild_call`: replace the offense, unless a comment lies inside it.
    fn rebuild_call(&self, begin: usize, end: usize, replacement: Vec<u8>) -> Option<Corrector> {
        let comment_in = self.file.parse.comments().any(|c| {
            let (cb, ce) = range(&c.location());
            cb >= begin && ce <= end
        });
        if comment_in {
            return None;
        }
        let mut c = Corrector::new(self.src.len());
        c.replace(begin, end, replacement).ok()?;
        Some(c)
    }

    fn remove_brackets(
        &self,
        call: &CallNode<'_>,
        arrays: &[ArrayNode<'_>],
        send_end: usize,
    ) -> Option<Corrector> {
        let last = arrays.len() - 1;
        let mut closing = Vec::with_capacity(arrays.len());
        for (i, array) in arrays.iter().enumerate() {
            let close = range(&array.closing_loc()?);
            let r = if i == last && !self.trailing_comma(call, array, send_end) {
                close
            } else {
                let last_child = array.elements().iter().last()?;
                (last_child.location().end() as usize, close.1)
            };
            if !only_closing_bracket(&self.src[r.0..r.1]) {
                return None;
            }
            closing.push(r);
        }

        let mut c = Corrector::new(self.src.len());
        let selector = range(&call.message_loc()?);
        let (send_begin, _) = send_range(call);
        let index = self.file.source.line_index();
        let single_line = index.line_of(send_begin) == index.line_of(send_end);
        if call.opening_loc().is_some() || single_line {
            c.replace(selector.0, selector.1, "push").ok()?;
        } else {
            let first_begin = arrays[0].location().start() as usize;
            c.replace(selector.0, first_begin, "push(").ok()?;
            let close = range(&arrays[last].closing_loc()?);
            c.insert_after(close.0, close.1, ")").ok()?;
        }
        for (array, r) in arrays.iter().zip(closing) {
            let open = range(&array.opening_loc()?);
            c.remove(open.0, open.1).ok()?;
            c.remove(r.0, r.1).ok()?;
        }
        Some(c)
    }

    /// `trailing_comma?(node)`: in a parenthesized call, whether the token
    /// after the last argument's last token is a comma.
    fn trailing_comma(&self, call: &CallNode<'_>, last: &ArrayNode<'_>, send_end: usize) -> bool {
        if call.opening_loc().is_none() {
            return false;
        }
        let tokens = self.file.tokens();
        let (Some(i), Some(stop)) = (
            tokens.last_index_of(last.location().end() as usize),
            tokens.last_index_of(send_end),
        ) else {
            return false;
        };
        i < stop && tokens.sorted_at(i + 1).comma()
    }
}

impl<'pr> Visit<'pr> for Checker<'_, '_> {
    fn visit_call_node(&mut self, node: &CallNode<'pr>) {
        if node.name().as_slice() == b"concat" {
            self.check(node);
        }
        ruby_prism::visit_call_node(self, node);
    }
}

#[cfg(test)]
mod tests {
    //! Spot checks; expectations taken from upstream RuboCop 1.92.3.

    use super::*;
    use crate::config::{ConfigOptions, ConfigStore};
    use crate::cops::{FileContext, NativeCop};
    use crate::source::SourceFile;

    /// Each offense's message and the source with its correction applied.
    fn run(src: &str) -> Vec<(String, Option<String>)> {
        let dir = std::env::temp_dir().join(format!(
            "rubocop-native-concat-array-literals-{}-{}",
            std::process::id(),
            src.len()
        ));
        std::fs::create_dir_all(&dir).unwrap();
        std::fs::write(
            dir.join(".rubocop.yml"),
            "AllCops:\n  TargetRubyVersion: 3.4\n",
        )
        .unwrap();
        let mut opts = ConfigOptions::new(dir.clone());
        opts.home = None;
        opts.xdg_config_home = None;
        let store = ConfigStore::new(opts).unwrap();
        let config = store.for_dir(&dir).unwrap();
        let cop_config = config.for_badge_owned(COP_NAME);
        let cop = ConcatArrayLiterals.configure(&cop_config, &config).unwrap();
        let path = dir.join("t.rb");
        let source = SourceFile::from_bytes(path.clone(), src.as_bytes().to_vec());
        let parse = ruby_prism::parse(&source.raw);
        let file = FileContext::new(&path, &source, &parse, &config);
        let mut offenses = cop.investigate(&file);
        offenses.sort_by_key(|o| o.begin);
        let _ = std::fs::remove_dir_all(&dir);
        offenses
            .into_iter()
            .map(|o| {
                assert_eq!(o.correctable, o.corrector.is_some());
                let fixed = o
                    .corrector
                    .map(|c| String::from_utf8(c.rewrite(src.as_bytes())).unwrap());
                (o.message, fixed)
            })
            .collect()
    }

    fn one(src: &str) -> (String, Option<String>) {
        let mut v = run(src);
        assert_eq!(v.len(), 1, "{src}");
        v.pop().unwrap()
    }

    #[test]
    fn brackets_removed_in_place() {
        let (m, c) = one("arr&.concat([foo, bar], [baz])\n");
        assert_eq!(
            m,
            "Use `push(foo, bar, baz)` instead of `concat([foo, bar], [baz])`."
        );
        assert_eq!(c.unwrap(), "arr&.push(foo, bar, baz)\n");
        let (_, c) = one("arr.concat [foo], [\n  bar\n]\n");
        assert_eq!(c.unwrap(), "arr.push(foo, \n  bar\n)\n");
        let (_, c) = one("arr.concat([\n  foo,\n], [\n  bar,\n],)\n");
        assert_eq!(c.unwrap(), "arr.push(\n  foo, \n  bar,)\n");
    }

    #[test]
    fn percent_literals() {
        let (m, c) = one("arr.concat(%i[a b? a-b], %w[c\\ d])\n");
        assert_eq!(
            m,
            "Use `push(:a, :b?, :\"a-b\", \"c d\")` instead of `concat(%i[a b? a-b], %w[c\\ d])`."
        );
        assert_eq!(c.unwrap(), "arr.push(:a, :b?, :\"a-b\", \"c d\")\n");
        let (m, c) = one("arr.concat(%W[item #{foo}])\n");
        assert_eq!(
            m,
            "Use `push` with elements as arguments without array brackets instead of \
             `concat(%W[item #{foo}])`."
        );
        assert_eq!(c, None);
    }

    #[test]
    fn rebuilt_unless_a_comment_is_inside() {
        let (_, c) = one("arr.concat([], [b]) # comment\n");
        assert_eq!(c.unwrap(), "arr.push(b) # comment\n");
        let (_, c) = one("arr.concat([ # keep me\n], [\n  'b'\n])\n");
        assert_eq!(c, None);
    }

    #[test]
    fn binary_message_keeps_source_bytes() {
        let src = b"# encoding: binary\narr.concat([\"\xff\"], %w[\xe9])\n";
        let dir = std::env::temp_dir().join(format!(
            "rubocop-native-concat-array-literals-bin-{}",
            std::process::id()
        ));
        std::fs::create_dir_all(&dir).unwrap();
        let mut opts = ConfigOptions::new(dir.clone());
        opts.home = None;
        opts.xdg_config_home = None;
        let store = ConfigStore::new(opts).unwrap();
        let config = store.for_dir(&dir).unwrap();
        let cop_config = config.for_badge_owned(COP_NAME);
        let cop = ConcatArrayLiterals.configure(&cop_config, &config).unwrap();
        let path = dir.join("t.rb");
        let source = SourceFile::from_bytes(path.clone(), src.to_vec());
        let parse = ruby_prism::parse(&source.raw);
        let file = FileContext::new(&path, &source, &parse, &config);
        let offenses = cop.investigate(&file);
        let _ = std::fs::remove_dir_all(&dir);
        assert_eq!(offenses.len(), 1);
        assert_eq!(
            offenses[0].message_state,
            Some(crate::rstring::State::FORMATTED_BINARY)
        );
        assert_eq!(
            &*offenses[0].message_bytes(),
            &b"Use `push(\"\xff\", \"\\xE9\")` instead of `concat([\"\xff\"], %w[\xe9])`."[..]
        );
    }

    #[test]
    fn skipped_shapes() {
        for src in [
            "arr.concat(items)\n",
            "arr.concat([a], b)\n",
            "arr.concat([a], &b)\n",
            "arr.concat\n",
        ] {
            assert!(run(src).is_empty(), "{src}");
        }
    }
}
