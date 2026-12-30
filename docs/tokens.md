# Token stream (`src/tokens`)

Many upstream cops (most of `Layout`, some of `Style` and `Lint`) walk
`processed_source.tokens` instead of the AST. `src/tokens` gives native cops
the same stream: Parser gem token types (`tCOMMA`, `kEND`, ...), ranges,
texts and order. A cop gets it with `FileContext::tokens()`, built once per
file on first use; the API is documented in `src/tokens/mod.blood`.

## How upstream builds tokens

RuboCop 1.92.3 (rubocop-ast 1.53.0) picks the lexer from the target Ruby
version and `AllCops: ParserEngine` (`Config#parser_engine`):

| target Ruby | engine | tokens come from |
|---|---|---|
| 3.3 and later | `parser_prism` (default) | Prism's lexer, converted by `RuboCop::AST::PrismLexer` |
| before 3.3 | `parser_whitequark` (default) | the Parser gem's own (Ragel) lexer |

Both lex the buffer's source, in which CRLF has become LF.

## How we build them

1. Run Prism 2.1.0 (the C library vendored by `ruby-prism-sys`) with a lex
   callback (`pm_parser_lex_callback_set`): the same token stream
   `Prism.parse_lex` gives Ruby. This is a second Prism pass over the file,
   made only when a cop asks for tokens. A file with CRLF line endings is
   lexed with LF endings, as upstream does, and the ranges are mapped back to
   `SourceFile::raw` byte offsets so they line up with the AST.
2. `lex::translate` is a line-by-line port of `PrismLexer#to_a`, quirks
   included (string unescaping, squiggly heredoc trimming, line
   continuations, `tNL` after comments, `tUNARY_NUM`, `tREGEXP_OPT`,
   numeric `to_s`).
3. For `parser_whitequark`, a few placements follow the Parser gem's lexer
   instead. Each was found by the differential test below:
   - `tFID` is `tIDENTIFIER` for the method names of `def`, `def recv.`,
     `alias` and `undef` (read off the AST);
   - the newline deferred past a run of comments comes out at the first
     *empty* line in the run (whitespace-only lines, and empty lines in the
     bodies of the line's heredocs, do not count), and is also deferred when whitespace-only lines precede the comment; it comes
     out before an `=begin` comment, and before a comment that ends the file
     without a newline;
   - the newline of a line that opens a heredoc and ends in a method name or
     constant (not a local variable) sits after the heredoc's terminator
     (Parser looks past the body for a leading `.`);
   - the newline after `def m(a, ...)` (leading parameters before `...`) is a
     `tNL`; Prism ignores it;
   - a `+` before a number is `tUNARY_NUM`, split off floats, rationals and
     imaginaries as well as integers;
   - a comment keeps a CR at its end (before the newline of a raw
     `\r\r\n`, which is `\r\n` in the buffer source, or at the end of the
     file); `PrismLexer` chomps it;
   - an `=begin`/`=end` comment that ends the file without a newline ends
     two characters past the end of the buffer, as Parser reports it.

## Verification

`bench/tokens/difftest.rb` compares the native stream with upstream's
`processed_source.tokens` (type, `begin_pos`, `end_pos`, text) file by file:

```
ruby bench/tokens/difftest.rb --ruby 3.4 DIR...   # Prism-based tokens
ruby bench/tokens/difftest.rb --ruby 2.7 DIR...   # Parser gem tokens
```

Results on 2026-11-19, the whole corpus (`$CORPUS/src`: rails, mastodon,
discourse, sinatra, rubocop-rspec; `$CORPUS/specs`: the four spec suites):

| lexer | files compared | identical | differ |
|---|---:|---:|---:|
| Prism (target 3.4) | 67,602 | 67,602 | 0 |
| Parser gem (target 2.7) | 64,431 | 64,397 | 34 |

CI runs both modes on sinatra.

## Known gaps (Parser gem lexer only)

The 34 remaining files differ only in rare string tokens. None changes the
type or position of punctuation, operators, keywords, comments or newlines
outside strings. A cop port that reads these tokens' texts must check its own
diffs; fix the gap here rather than in the cop.

- Squiggly heredocs whose lines are split by interpolation or line
  continuations: Parser dedents some content lines that Prism's translation
  leaves indented (e.g. `"    qux\n"` vs `"qux\n"`), and a tab-only line
  keeps its tab.
- `\M-`/`\C-`/`\c` escapes followed by a space, and backslashes before `\`
  in single-quoted heredocs and regexps inside heredocs: unescaped text
  differs.
- A line continuation inside a string, xstring, regexp or symbol literal:
  Parser emits one `tSTRING_CONTENT` for both lines.
- `"#$+"`: the back reference is a `tGVAR` in Parser.
- `"...#$-..."` (a `#$` that is not interpolation): Parser keeps
  `tSTRING_BEG`/`tSTRING_CONTENT`/`tSTRING_END` instead of one `tSTRING`.
- A regexp whose closing `/` follows an escaped delimiter in one spec
  example: Parser emits the closing `tSTRING_END`, the translation does not.
