//! `Lint/DataDefineOverride`, matched on Prism's AST.
//!
//! Upstream's `on_send` matches `(send (const {nil? cbase} :Data) :define
//! ...)`: a `.`/`::` call (no `&.`, no `on_csend`) of `define` on `Data` or
//! `::Data`. Each argument that is a Parser `sym` or `str` whose value names
//! one of `DATA_METHOD_NAMES` is an offense at the argument's range, with
//! the value's `inspect` in the message (all names are plain ASCII, so that
//! is `:name` or `"name"`). Splats, hashes, block passes and `dsym`/`dstr`
//! arguments are skipped.
//!
//! Which Prism literals are Parser `sym`/`str` is as in
//! `Lint/SymbolConversion`: a `SymbolNode` with a non-empty value on one
//! physical line (line continuations included), a `StringNode` that is not
//! split into several lines (a heredoc of exactly one line counts).
//!
//! Upstream calls `to_sym` on every `str` value, which raises
//! `EncodingError` for a value that is not valid UTF-8 (`"\xff"`): that is
//! reported as a cop error at the `send`, and the call's remaining
//! arguments are not checked. In a transcoded source the value is rebuilt
//! with `Lint/SymbolConversion`'s `segment_value` (literal text decoded,
//! escape bytes raw), so `"あ\xff"` in EUC-JP raises as upstream does.

use super::lint_symbol_conversion::segment_value;
use super::style_string_hash_keys::symbol::{utf8_external, utf8_inspect};
use super::style_string_literals::{ValueEncoding, line_chunks};
use super::util::{is_global_const, offense};
use crate::offense::{Offense, Severity};
use ruby_prism::{CallNode, Location, StringNode, SymbolNode, Visit};

pub const COP_NAME: &str = "Lint/DataDefineOverride";

/// This cop's entry ([`super::Cop`]).
pub const COP: super::Cop = super::Cop {
    status: super::Status::Verified,
    native: Some(&DataDefineOverride),
    notes: "0 diffs (offenses and EncodingError cop errors): spec corpus, default/src corpora, repo and rubocop spec-suite difftests, edge files at TargetRubyVersion 2.7/3.1/3.2/3.4 with --only and Enabled: true (Data/::Data.define with and without blocks, numblock/itblock, &., Data::define, every member name as sym and str, %s/%q/%Q/?c/heredoc/escape/line-continuation literals, dsym/dstr, splats, invalid-UTF-8 values, CRLF, ISO-8859-1, Shift_JIS, binary); no options, no autocorrect",
};

/// `Data.define.instance_methods.sort` in Ruby 4.0.0, as upstream lists it.
const DATA_METHOD_NAMES: &[&[u8]] = &[
    b"!",
    b"!=",
    b"!~",
    b"<=>",
    b"==",
    b"===",
    b"__id__",
    b"__send__",
    b"class",
    b"clone",
    b"deconstruct",
    b"deconstruct_keys",
    b"define_singleton_method",
    b"display",
    b"dup",
    b"enum_for",
    b"eql?",
    b"equal?",
    b"extend",
    b"freeze",
    b"frozen?",
    b"hash",
    b"inspect",
    b"instance_eval",
    b"instance_exec",
    b"instance_of?",
    b"instance_variable_defined?",
    b"instance_variable_get",
    b"instance_variable_set",
    b"instance_variables",
    b"is_a?",
    b"itself",
    b"kind_of?",
    b"members",
    b"method",
    b"methods",
    b"nil?",
    b"object_id",
    b"private_methods",
    b"protected_methods",
    b"public_method",
    b"public_methods",
    b"public_send",
    b"remove_instance_variable",
    b"respond_to?",
    b"send",
    b"singleton_class",
    b"singleton_method",
    b"singleton_methods",
    b"tap",
    b"then",
    b"to_enum",
    b"to_h",
    b"to_s",
    b"with",
    b"yield_self",
];

pub struct DataDefineOverride;

struct Configured;

impl super::NativeCop for DataDefineOverride {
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
}

impl super::ConfiguredCop for Configured {
    fn investigate(&self, file: &super::FileContext<'_>) -> Vec<Offense> {
        let mut v = Checker {
            file,
            src: &file.source.raw,
            enc: ValueEncoding::of(file.source),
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
    offenses: Vec<Offense>,
}

fn range(l: &Location<'_>) -> (usize, usize) {
    (l.start() as usize, l.end() as usize)
}

impl Checker<'_, '_> {
    /// Whether a `StringNode` is a Parser `str` (not a `dstr`).
    fn string_is_str(&self, s: &StringNode<'_>) -> bool {
        let Some(open) = s.opening_loc() else {
            return true;
        };
        let open = open.as_slice();
        let (cb, ce) = range(&s.content_loc());
        if open.starts_with(b"<<") {
            return self.src[cb..ce].iter().filter(|&&b| b == b'\n').count() == 1;
        }
        if open == b"?" {
            return true;
        }
        let interpolating = !(open == b"'" || open.starts_with(b"%q"));
        if line_chunks(self.src, cb, ce, interpolating).len() > 1 {
            return false;
        }
        !(open.starts_with(b"%") && s.unescaped().is_empty())
    }

    /// Whether a `SymbolNode` is a Parser `sym` (not a `dsym`).
    fn symbol_is_sym(&self, s: &SymbolNode<'_>) -> bool {
        if s.unescaped().is_empty() {
            return false;
        }
        let interpolating = s
            .opening_loc()
            .is_some_and(|o| o.as_slice().ends_with(b"\""));
        let (vb, ve) = range(&s.content_loc());
        line_chunks(self.src, vb, ve, interpolating).len() == 1
    }

    /// The `str`'s value as upstream's Ruby string holds it, when `to_sym`
    /// raises `EncodingError` on it (not valid UTF-8); `None` otherwise. A
    /// binary source's values never raise. In a source of another encoding
    /// Parser's value is the literal text transcoded to UTF-8 with escape
    /// bytes (`\xff`) kept raw, rebuilt as `Lint/SymbolConversion` does.
    fn invalid_symbol(&self, s: &StringNode<'_>) -> Option<Vec<u8>> {
        let unescaped = s.unescaped();
        if unescaped.is_ascii() {
            return None;
        }
        let value = match self.enc {
            ValueEncoding::Binary => return None,
            ValueEncoding::Utf8 => unescaped.to_vec(),
            ValueEncoding::Transcoded(source) => {
                let (mut cb, ce) = range(&s.content_loc());
                // A `str` heredoc has one line; `<<~` drops its leading
                // spaces and tabs, which Prism's `unescaped` leaves out.
                if s.opening_loc()
                    .is_some_and(|o| o.as_slice().starts_with(b"<<~"))
                {
                    while cb < ce && matches!(self.src[cb], b' ' | b'\t') {
                        cb += 1;
                    }
                }
                if &self.src[cb..ce] == unescaped {
                    return None;
                }
                segment_value(source, &self.src[cb..ce], unescaped)?
            }
        };
        std::str::from_utf8(&value).is_err().then_some(value)
    }

    fn on_send(&mut self, call: &CallNode<'_>) {
        if call.name().as_slice() != b"define" || call.is_safe_navigation() {
            return;
        }
        if !call
            .receiver()
            .is_some_and(|r| is_global_const(&r, &[b"Data"]))
        {
            return;
        }
        let Some(args) = call.arguments() else {
            return;
        };
        for arg in args.arguments().iter() {
            let (value, symbol) = if let Some(s) = arg.as_symbol_node() {
                if !self.symbol_is_sym(&s) {
                    continue;
                }
                (s.unescaped().to_vec(), true)
            } else if let Some(s) = arg.as_string_node() {
                if !self.string_is_str(&s) {
                    continue;
                }
                if let Some(value) = self.invalid_symbol(&s) {
                    self.encoding_error(call, &value);
                    return;
                }
                (s.unescaped().to_vec(), false)
            } else {
                continue;
            };
            if !DATA_METHOD_NAMES.contains(&value.as_slice()) {
                continue;
            }
            let name = String::from_utf8_lossy(&value);
            let shown = if symbol {
                format!(":{name}")
            } else {
                format!("\"{name}\"")
            };
            let (b, e) = range(&arg.location());
            self.offenses.push(offense(
                COP_NAME,
                Severity::Warning,
                format!("`{shown}` member overrides `Data#{name}` and it may be unexpected."),
                b,
                e,
                None,
            ));
        }
    }

    fn encoding_error(&self, call: &CallNode<'_>, value: &[u8]) {
        let (begin, _) = range(&call.location());
        let (line, col) = self.file.source.line_index().line_col(begin);
        self.file.cop_error(super::CopError {
            cop: COP_NAME,
            line: Some(line as u64),
            column: Some(col as u64),
            class: "EncodingError".to_string(),
            message: format!(
                "invalid symbol in encoding UTF-8 :{}",
                utf8_inspect(value, utf8_external())
            ),
        });
    }
}

impl<'pr> Visit<'pr> for Checker<'_, '_> {
    fn visit_call_node(&mut self, node: &CallNode<'pr>) {
        self.on_send(node);
        ruby_prism::visit_call_node(self, node);
    }
}

#[cfg(test)]
mod tests {
    use crate::config::{ConfigOptions, ConfigStore};
    use crate::cops::{CopError, FileContext, NativeCop};
    use crate::offense::Offense;
    use crate::source::SourceFile;

    fn run(src: &(impl AsRef<[u8]> + ?Sized)) -> (Vec<Offense>, Vec<CopError>) {
        let dir = std::env::temp_dir();
        let mut opts = ConfigOptions::new(dir.clone());
        opts.home = None;
        opts.xdg_config_home = None;
        let store = ConfigStore::new(opts).unwrap();
        let config = store.default_config().unwrap();
        let cop = super::DataDefineOverride
            .configure(&config.for_badge_owned(super::COP_NAME), &config)
            .unwrap();
        let path = dir.join("t.rb");
        let source = SourceFile::from_bytes(path.clone(), src.as_ref().to_vec());
        let parse = ruby_prism::parse(&source.raw);
        let file = FileContext::new(&path, &source, &parse, &config);
        let offenses = cop.investigate(&file);
        let errors = file.errors.borrow().clone();
        (offenses, errors)
    }

    fn offenses(src: &str) -> Vec<(String, String)> {
        run(src)
            .0
            .into_iter()
            .map(|o| (src[o.begin..o.end].to_string(), o.message))
            .collect()
    }

    #[test]
    fn flags_symbol_and_string_members() {
        let src = "Bad = Data.define(:members, \"clone\", :id, :to_s)\n";
        assert_eq!(
            offenses(src),
            vec![
                (
                    ":members".to_string(),
                    "`:members` member overrides `Data#members` and it may be unexpected."
                        .to_string()
                ),
                (
                    "\"clone\"".to_string(),
                    "`\"clone\"` member overrides `Data#clone` and it may be unexpected."
                        .to_string()
                ),
                (
                    ":to_s".to_string(),
                    "`:to_s` member overrides `Data#to_s` and it may be unexpected.".to_string()
                ),
            ]
        );
    }

    #[test]
    fn receivers_and_call_shapes() {
        assert_eq!(offenses("::Data.define(:hash) do\nend\n").len(), 1);
        assert_eq!(offenses("Data::define(:hash)\n").len(), 1);
        assert_eq!(offenses("Data.define :==, :then\n").len(), 2);
        assert!(offenses("Data&.define(:hash)\n").is_empty());
        assert!(offenses("Foo::Data.define(:hash)\n").is_empty());
        assert!(offenses("define(:hash)\nStruct.new(:hash)\n").is_empty());
        assert!(offenses("Data.define\nData.define(*x, to_s: 1, &b)\n").is_empty());
        // Nested calls are each checked.
        assert_eq!(offenses("Data.define(:a, Data.define(:dup))\n").len(), 1);
    }

    #[test]
    fn parser_str_and_sym_shapes() {
        // `:"..."`, `%s()`, escapes and line continuations are `sym`/`str`.
        let src = "Data.define(:\"to_s\", %s(dup), \"to\\x5fs\", \"to_\\\ns\", :\"to_\\\ns\")\n";
        assert_eq!(offenses(src).len(), 5);
        // Interpolated, concatenated and multi-line literals are not.
        let src = "Data.define(:\"#{x}\", \"a\" \"b\", 'to_\\\ns', \"#{1}to_s\")\n";
        assert!(offenses(src).is_empty());
    }

    #[test]
    fn invalid_utf8_value_is_a_cop_error() {
        let (offenses, errors) =
            run("Data.define(:to_s, \"\\xff\", :inspect)\n::Data.define(:dup)\n");
        assert_eq!(offenses.len(), 2);
        assert_eq!(errors.len(), 1);
        assert_eq!(errors[0].line, Some(1));
        assert_eq!(errors[0].column, Some(0));
        assert_eq!(
            errors[0].message,
            "invalid symbol in encoding UTF-8 :\"\\xFF\""
        );
    }

    #[test]
    fn transcoded_literal_and_escape_is_a_cop_error() {
        // EUC-JP `"あ\xff"`: Parser's value is UTF-8 `あ` and a raw 0xFF.
        let src: &[u8] = b"# encoding: euc-jp\nData.define(:to_s, \"\xa4\xa2\\xff\", :hash)\nData.define(\"\xa4\xa2\", :dup)\n";
        let (offenses, errors) = run(src);
        assert_eq!(offenses.len(), 2);
        assert_eq!(errors.len(), 1);
        assert_eq!(errors[0].line, Some(2));
        assert!(
            errors[0].message.ends_with("\\xFF\""),
            "{}",
            errors[0].message
        );
    }
}
