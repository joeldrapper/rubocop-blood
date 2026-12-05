//! The token stream upstream cops see as `processed_source.tokens`.
//!
//! Many cops (most of `Layout`) walk RuboCop's tokens rather than the AST.
//! Those are the Parser gem's tokens (`RuboCop::AST::Token`: a type such as
//! `:tCOMMA`, a range and a text). Upstream builds them in one of two ways:
//!
//! - target Ruby 3.3 and later: from Prism's tokens, converted by
//!   `RuboCop::AST::PrismLexer` (rubocop-ast 1.53.0);
//! - target Ruby before 3.3: with the Parser gem's own lexer.
//!
//! This module reproduces the first exactly ([`lex`] is a port of
//! `PrismLexer#to_a` over Prism's own lexer). The two agree on every token a
//! cop is likely to look at (punctuation, operators, keywords, comments and
//! their positions); where they differ is listed in `docs/tokens.md`, which
//! also describes how the stream was verified against upstream.
//!
//! # Using it from a cop
//!
//! ```ignore
//! let tokens = file.tokens();              // built on first use, then cached
//! for pair in tokens.as_slice().windows(2) {   // processed_source.tokens.each_cons(2)
//!     let (t1, t2) = (&pair[0], &pair[1]);
//!     if t2.kind == Kind::tNL { continue; }
//!     let (line1, _) = tokens.line_col(t1.begin);
//!     ...
//! }
//! ```
//!
//! - [`Tokens::as_slice`] is `processed_source.tokens`, in upstream's order
//!   (lexing order: a heredoc's body follows its opener, before the rest of
//!   the opener's line).
//! - [`Tokens::sorted`] is `sorted_tokens` (by `begin_pos`), and
//!   [`Tokens::within`], [`Tokens::first_index_of`] and
//!   [`Tokens::last_index_of`] mirror `tokens_within`, `first_token_index`
//!   and `last_token_index`.
//! - [`Token::begin`]/[`Token::end`] are byte offsets into
//!   `SourceFile::raw`, like every position in this crate, so they line up
//!   with Prism's node locations. Use [`Tokens::line_col`] (1-based line,
//!   0-based character column, as `token.line`/`token.column`).
//! - [`Tokens::text`] is `token.text` (the Parser token's value `to_s`'d:
//!   unescaped string contents, `""` for `tNL`, `16` for `0x10`).
//! - The `Token` predicates (`comma`, `left_parens`, `equal_sign`, ...) and
//!   [`Tokens::space_after`]/[`Tokens::space_before`] are the methods of
//!   `RuboCop::AST::Token` with the same names.

mod fname;
mod lex;
mod prism_types;
mod values;
pub(crate) use values::unescape_string;

use crate::source::{LineIndex, SourceFile};
use std::borrow::Cow;

macro_rules! kinds {
    ($($k:ident),* $(,)?) => {
        /// A Parser gem token type (`RuboCop::AST::Token#type`).
        #[allow(non_camel_case_types)]
        #[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
        pub enum Kind { $($k),* }

        impl Kind {
            /// The type's name as upstream prints it (`:tCOMMA` -> `tCOMMA`).
            pub fn name(self) -> &'static str {
                match self { $(Kind::$k => stringify!($k)),* }
            }
        }
    };
}

kinds!(
    tAMPER2,
    tANDOP,
    tOP_ASGN,
    tANDDOT,
    tBACK_REF,
    tBACK_REF2,
    tBANG,
    tNEQ,
    tNMATCH,
    tLCURLY,
    tLBRACE_ARG,
    tLBRACE,
    tRCURLY,
    tLBRACK2,
    tLBRACK,
    tAREF,
    tASET,
    tRBRACK,
    tCARET,
    tCHARACTER,
    tCVAR,
    tCOLON,
    tCOLON2,
    tCOMMA,
    tCOMMENT,
    tCONSTANT,
    tDOT,
    tDOT2,
    tDOT3,
    tSTRING_DBEG,
    tSTRING_DEND,
    tSTRING_DVAR,
    tEQL,
    tEQ,
    tEQQ,
    tASSOC,
    tMATCH,
    tFLOAT,
    tIMAGINARY,
    tRATIONAL,
    tGVAR,
    tGT,
    tGEQ,
    tRSHFT,
    tSTRING_BEG,
    tSTRING_END,
    tIDENTIFIER,
    tIVAR,
    tINTEGER,
    kALIAS,
    kAND,
    kBEGIN,
    klBEGIN,
    kBREAK,
    kCASE,
    kCLASS,
    kDEF,
    kDEFINED,
    kDO,
    kDO_BLOCK,
    kDO_LAMBDA,
    kDO_COND,
    kEND,
    klEND,
    kENSURE,
    kELSE,
    kELSIF,
    kFALSE,
    kFOR,
    kIF,
    kIF_MOD,
    kIN,
    kMODULE,
    kNEXT,
    kNIL,
    kNOT,
    kOR,
    kREDO,
    kRESCUE,
    kRESCUE_MOD,
    kRETRY,
    kRETURN,
    kSELF,
    kSUPER,
    kTHEN,
    kTRUE,
    kUNDEF,
    kUNLESS,
    kUNLESS_MOD,
    kUNTIL,
    kUNTIL_MOD,
    kWHEN,
    kWHILE,
    kWHILE_MOD,
    kYIELD,
    k__ENCODING__,
    k__FILE__,
    k__LINE__,
    tLABEL,
    tLABEL_END,
    tLAMBEG,
    tLT,
    tLEQ,
    tCMP,
    tLSHFT,
    tFID,
    tMINUS,
    tLAMBDA,
    tNL,
    tNTH_REF,
    tLPAREN2,
    tLPAREN,
    tLPAREN_ARG,
    tRPAREN,
    tPERCENT,
    tQSYMBOLS_BEG,
    tQWORDS_BEG,
    tSYMBOLS_BEG,
    tWORDS_BEG,
    tXSTRING_BEG,
    tPLUS,
    tPIPE,
    tOROP,
    tEH,
    tREGEXP_BEG,
    tSEMI,
    tDIVIDE,
    tSTAR2,
    tPOW,
    tSTRING_CONTENT,
    tSYMBEG,
    tTILDE,
    tAMPER,
    tCOLON3,
    tBDOT2,
    tBDOT3,
    tUMINUS,
    tUNARY_NUM,
    tUPLUS,
    tSTAR,
    tDSTAR,
    tSPACE,
    tSTRING,
    tSYMBOL,
    tREGEXP_OPT,
);

/// A token's text, resolved by [`Tokens::text`].
#[derive(Clone, Debug, PartialEq, Eq)]
enum Text {
    /// `nil` in Parser (`tNL`, `tSPACE`, `tSTRING_DVAR`): `""`.
    Nil,
    /// A slice of the source Prism lexed.
    Slice(u32, u32),
    Owned(Box<[u8]>),
}

/// One token (`RuboCop::AST::Token`).
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Token {
    pub kind: Kind,
    /// Byte offsets into `SourceFile::raw` (`begin_pos`/`end_pos`).
    pub begin: usize,
    pub end: usize,
    text: Text,
}

impl Token {
    pub fn comment(&self) -> bool {
        self.kind == Kind::tCOMMENT
    }
    pub fn semicolon(&self) -> bool {
        self.kind == Kind::tSEMI
    }
    pub fn left_array_bracket(&self) -> bool {
        self.kind == Kind::tLBRACK
    }
    pub fn left_ref_bracket(&self) -> bool {
        self.kind == Kind::tLBRACK2
    }
    pub fn left_bracket(&self) -> bool {
        matches!(self.kind, Kind::tLBRACK | Kind::tLBRACK2)
    }
    pub fn right_bracket(&self) -> bool {
        self.kind == Kind::tRBRACK
    }
    pub fn left_brace(&self) -> bool {
        self.kind == Kind::tLBRACE
    }
    pub fn left_curly_brace(&self) -> bool {
        matches!(self.kind, Kind::tLCURLY | Kind::tLAMBEG)
    }
    pub fn right_curly_brace(&self) -> bool {
        self.kind == Kind::tRCURLY
    }
    pub fn left_parens(&self) -> bool {
        matches!(self.kind, Kind::tLPAREN | Kind::tLPAREN2)
    }
    pub fn right_parens(&self) -> bool {
        self.kind == Kind::tRPAREN
    }
    pub fn comma(&self) -> bool {
        self.kind == Kind::tCOMMA
    }
    pub fn dot(&self) -> bool {
        self.kind == Kind::tDOT
    }
    pub fn regexp_dots(&self) -> bool {
        matches!(self.kind, Kind::tDOT2 | Kind::tDOT3)
    }
    pub fn rescue_modifier(&self) -> bool {
        self.kind == Kind::kRESCUE_MOD
    }
    pub fn end_kw(&self) -> bool {
        self.kind == Kind::kEND
    }
    pub fn equal_sign(&self) -> bool {
        matches!(self.kind, Kind::tEQL | Kind::tOP_ASGN)
    }
    pub fn new_line(&self) -> bool {
        self.kind == Kind::tNL
    }
}

/// A file's tokens.
pub struct Tokens<'a> {
    tokens: Vec<Token>,
    /// Indices of `tokens` by `begin` (stable), when not already sorted.
    order: Option<Vec<u32>>,
    /// The source as Prism lexed it (`Buffer#source`: UTF-8 with CRLF turned
    /// into LF), which `Text::Slice` indexes.
    lexed: Cow<'a, [u8]>,
    raw: &'a [u8],
    index: &'a LineIndex,
}

impl<'a> Tokens<'a> {
    /// Lexes `file` (one Prism parses without errors) as upstream does for
    /// target Ruby 3.3+.
    pub fn new(file: &'a SourceFile) -> Tokens<'a> {
        Tokens::build(file, None)
    }

    /// The tokens upstream gets from the Parser gem's lexer (target Ruby
    /// below 3.3, or `ParserEngine: parser_whitequark`). `root` is Prism's
    /// parse of `file.raw`.
    pub fn whitequark(file: &'a SourceFile, root: &ruby_prism::Node<'_>) -> Tokens<'a> {
        Tokens::build(file, Some(root))
    }

    /// The tokens a cop sees for `file` under its configuration.
    pub fn for_file(
        file: &'a SourceFile,
        root: &ruby_prism::Node<'_>,
        config: &crate::config::Config,
    ) -> Tokens<'a> {
        if config.parser_engine() == "parser_whitequark" {
            Tokens::whitequark(file, root)
        } else {
            Tokens::new(file)
        }
    }

    fn build(file: &'a SourceFile, whitequark: Option<&ruby_prism::Node<'_>>) -> Tokens<'a> {
        let raw = &file.raw[..];
        // Upstream lexes `Buffer#source`: UTF-8, with LF line endings.
        let (lexed, map): (Cow<'a, [u8]>, Option<Vec<u32>>) = match file.buffer_source() {
            Some((src, map)) => (Cow::Owned(src), Some(map)),
            None => (Cow::Borrowed(raw), None),
        };
        // `encoding: false` (upstream's Prism option for every non-binary
        // buffer): the magic comment does not change the encoding.
        let mut ptoks = lex::prism_lex(&lexed, !file.encoding().is_binary());
        // A raw `__END__\r\r\n` line is `__END__\r\n` in the buffer source.
        // Prism ends the program there; the Parser gem's lexer only takes
        // `__END__` before LF, so it reads an identifier and lexes on.
        // Blanking that CR (same length, inside no token) gives Prism the
        // same reading.
        let mut lexed = lexed;
        if whitequark.is_some()
            && let Some(end) = ptoks.iter().find(|p| p.t == prism_types::__END__)
        {
            let cr = end.start as usize + "__END__".len();
            if lexed.get(cr..cr + 2) == Some(b"\r\n") {
                lexed.to_mut()[cr] = b' ';
                ptoks = lex::prism_lex(&lexed, !file.encoding().is_binary());
            }
        }
        let lexed = lexed;
        let to_lexed = |r: usize| match &map {
            Some(m) => m.partition_point(|&x| (x as usize) < r),
            None => r,
        };
        let wq = whitequark.map(|root| lex::Whitequark {
            lvar_reads: fname::lvar_reads(root)
                .into_iter()
                .map(|r| to_lexed(r) as u32)
                .collect(),
        });
        let mut tokens = lex::translate(&lexed, &ptoks, wq.as_ref());
        if let Some(m) = &map {
            // An offset past the end (Parser's range for an `=begin`
            // comment at the end of the file) stays that far past it.
            let last = m.len() - 1;
            let to_raw = |o: usize| m[o.min(last)] as usize + o.saturating_sub(last);
            for t in &mut tokens {
                t.begin = to_raw(t.begin);
                t.end = to_raw(t.end);
            }
        }
        if let Some(root) = whitequark {
            // Parser's lexer reads a method name after `def`, `def recv.`,
            // `alias` and `undef` as tIDENTIFIER even with `?`/`!`.
            let names = fname::positions(root);
            for t in &mut tokens {
                if t.kind == Kind::tFID && names.binary_search(&t.begin).is_ok() {
                    t.kind = Kind::tIDENTIFIER;
                }
                // Parser's lexer starts a constant only at an ASCII capital:
                // `Été` is a tIDENTIFIER there, a CONSTANT in Prism.
                if t.kind == Kind::tCONSTANT && file.raw.get(t.begin).is_some_and(|&b| b >= 0x80) {
                    t.kind = Kind::tIDENTIFIER;
                }
            }
            if let Some(i) = indented_end_marker(&tokens, file.raw.as_ref()) {
                tokens.truncate(i);
            }
        }
        let sorted = tokens.windows(2).all(|w| w[0].begin <= w[1].begin);
        let order = (!sorted).then(|| {
            let mut o: Vec<u32> = (0..tokens.len() as u32).collect();
            o.sort_by_key(|&i| tokens[i as usize].begin);
            o
        });
        Tokens {
            tokens,
            order,
            lexed,
            raw,
            index: file.line_index(),
        }
    }

    /// `processed_source.tokens`.
    pub fn as_slice(&self) -> &[Token] {
        &self.tokens
    }

    pub fn len(&self) -> usize {
        self.tokens.len()
    }

    pub fn is_empty(&self) -> bool {
        self.tokens.is_empty()
    }

    /// The `i`-th token of `sorted_tokens`.
    pub fn sorted_at(&self, i: usize) -> &Token {
        match &self.order {
            Some(o) => &self.tokens[o[i] as usize],
            None => &self.tokens[i],
        }
    }

    /// `processed_source.sorted_tokens` (by `begin_pos`).
    pub fn sorted(&self) -> impl Iterator<Item = &Token> + '_ {
        (0..self.tokens.len()).map(|i| self.sorted_at(i))
    }

    /// `first_token_index(range)`: the first sorted index whose token
    /// begins at or after `begin`.
    pub fn first_index_of(&self, begin: usize) -> Option<usize> {
        let i = partition(self.tokens.len(), |i| self.sorted_at(i).begin < begin);
        (i < self.tokens.len()).then_some(i)
    }

    /// `last_token_index(range)`: the first sorted index whose token ends at
    /// or after `end`.
    pub fn last_index_of(&self, end: usize) -> Option<usize> {
        let i = partition(self.tokens.len(), |i| self.sorted_at(i).end < end);
        (i < self.tokens.len()).then_some(i)
    }

    /// `tokens_within(range)`: sorted tokens from `first_index_of(begin)` to
    /// `last_index_of(end)` inclusive (a missing bound is the stream's end,
    /// as Ruby's `sorted_tokens[nil..x]`/`[x..nil]`).
    pub fn within(&self, begin: usize, end: usize) -> impl Iterator<Item = &Token> + '_ {
        let first = self.first_index_of(begin).unwrap_or(0);
        let last = self.last_index_of(end).map_or(self.tokens.len(), |l| l + 1);
        (first..last.max(first)).map(|i| self.sorted_at(i))
    }

    /// `token.text`.
    pub fn text<'s>(&'s self, t: &'s Token) -> Cow<'s, [u8]> {
        match &t.text {
            Text::Nil => Cow::Borrowed(&[]),
            Text::Slice(b, e) => Cow::Borrowed(&self.lexed[*b as usize..*e as usize]),
            Text::Owned(v) => Cow::Borrowed(v),
        }
    }

    /// `token.text` as (lossy) UTF-8.
    pub fn text_str<'s>(&'s self, t: &'s Token) -> Cow<'s, str> {
        match self.text(t) {
            Cow::Borrowed(b) => String::from_utf8_lossy(b),
            Cow::Owned(b) => Cow::Owned(String::from_utf8_lossy(&b).into_owned()),
        }
    }

    /// (`token.line`, `token.column`) of a byte offset: 1-based line,
    /// 0-based character column.
    pub fn line_col(&self, byte: usize) -> (usize, usize) {
        self.index.line_col(byte)
    }

    /// `token.line`.
    pub fn line(&self, t: &Token) -> usize {
        self.index.line_of(t.begin) + 1
    }

    /// `token.space_after?`: the character at `end_pos` is whitespace.
    pub fn space_after(&self, t: &Token) -> bool {
        self.raw.get(t.end).is_some_and(|&b| values::is_space(b))
    }

    /// `token.space_before?`: the character before `begin_pos` (or at it,
    /// for a token at offset 0, as upstream) is whitespace.
    pub fn space_before(&self, t: &Token) -> bool {
        let pos = t.begin.saturating_sub(1);
        self.raw.get(pos).is_some_and(|&b| values::is_space(b))
    }
}

/// Parser's lexer (target Ruby below 3.3) skips blanks (space, tab, CR,
/// VT, FF) at the start of a
/// line before it looks for `__END__`, so `  __END__` alone on a line ends
/// the file where Ruby and Prism read an identifier. This holds only where
/// the lexer is at a line start: at the top of the file (after comments)
/// or after an emitted newline. A BOM before it counts as nothing either.
/// Returns the index of that token.
fn indented_end_marker(tokens: &[Token], raw: &[u8]) -> Option<usize> {
    let mut prev: Option<Kind> = None;
    for (i, t) in tokens.iter().enumerate() {
        if t.kind == Kind::tIDENTIFIER
            && matches!(prev, None | Some(Kind::tNL))
            && raw.get(t.begin..t.end) == Some(b"__END__".as_slice())
        {
            let line = raw[..t.begin]
                .iter()
                .rposition(|&b| b == b'\n')
                .map_or(0, |p| p + 1);
            let mut blanks = &raw[line..t.begin];
            if line == 0 {
                blanks = blanks.strip_prefix(b"\xEF\xBB\xBF").unwrap_or(blanks);
            }
            let rest = &raw[t.end..];
            if blanks
                .iter()
                .all(|&b| matches!(b, b' ' | b'\t' | b'\r' | b'\x0b' | b'\x0c'))
                && (rest.is_empty() || rest.starts_with(b"\n") || rest.starts_with(b"\r\n"))
            {
                return Some(i);
            }
        }
        if t.kind != Kind::tCOMMENT {
            prev = Some(t.kind);
        }
    }
    None
}

/// The first `i` in `0..n` for which `pred(i)` is false (`pred` must be true
/// on a prefix).
fn partition(n: usize, pred: impl Fn(usize) -> bool) -> usize {
    let (mut lo, mut hi) = (0, n);
    while lo < hi {
        let mid = (lo + hi) / 2;
        if pred(mid) {
            lo = mid + 1;
        } else {
            hi = mid;
        }
    }
    lo
}

/// `RUBOCOP_NATIVE_DUMP_TOKENS=1 rubocop-native FILE...`: prints each
/// file's tokens as one JSON line, `{"path":..,"tokens":[[type, begin,
/// end, text], ...]}` with character offsets (Parser's `begin_pos`), for
/// `bench/tokens/difftest.rb`. `text` is a string, or `{"hex": ...}` when
/// it is not valid UTF-8. `RUBOCOP_NATIVE_TOKENS_WHITEQUARK=1` dumps the
/// Parser gem lexer's stream ([`Tokens::whitequark`]).
pub fn dump_main(paths: &[std::ffi::OsString]) -> i32 {
    use std::io::Write;
    let stdout = std::io::stdout();
    let mut out = std::io::BufWriter::new(stdout.lock());
    let whitequark = std::env::var_os("RUBOCOP_NATIVE_TOKENS_WHITEQUARK").is_some_and(|v| v == "1");
    for p in paths {
        let path = std::path::Path::new(p);
        let src = match crate::source::SourceFile::read(path) {
            Ok(s) => s,
            Err(e) => {
                eprintln!("{}: {e}", path.display());
                continue;
            }
        };
        let parse = ruby_prism::parse(&src.raw);
        if parse.errors().next().is_some() || src.encoding_error().is_some() {
            let _ = writeln!(
                out,
                "{}",
                serde_json::json!({"path": p.to_string_lossy(), "skipped": true})
            );
            continue;
        }
        let toks = if whitequark {
            Tokens::whitequark(&src, &parse.node())
        } else {
            Tokens::new(&src)
        };
        let idx = src.line_index();
        let arr: Vec<serde_json::Value> = toks
            .as_slice()
            .iter()
            .map(|t| {
                let text = toks.text(t);
                let text = match std::str::from_utf8(&text) {
                    Ok(s) => serde_json::Value::String(s.to_string()),
                    Err(_) => serde_json::json!({"hex": text.iter().map(|b| format!("{b:02x}")).collect::<String>()}),
                };
                serde_json::json!([t.kind.name(), idx.char_offset(t.begin), idx.char_offset(t.end), text])
            })
            .collect();
        let _ = writeln!(
            out,
            "{}",
            serde_json::json!({"path": p.to_string_lossy(), "tokens": arr})
        );
    }
    0
}

#[cfg(test)]
mod tests;
