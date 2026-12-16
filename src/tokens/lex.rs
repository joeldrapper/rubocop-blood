//! Prism's lexer, and the translation of its tokens into the Parser gem's.
//!
//! [`prism_lex`] runs Prism 2.1.0's parser with a lex callback (the same
//! token stream `Prism.parse_lex` gives Ruby). [`translate`] is a port of
//! `RuboCop::AST::PrismLexer#to_a` (rubocop-ast 1.53.0), the conversion
//! upstream RuboCop uses for target Ruby 3.3 and later; it is kept close to
//! the original, including its quirks, so that a token's type, range and
//! text are exactly what a cop sees in `processed_source.tokens`.

use super::prism_types as pt;
use super::values::*;
use super::{Kind, Text, Token};
use ruby_prism_sys::{
    pm_arena_free, pm_arena_new, pm_options_encoding_locked_set, pm_options_free, pm_options_new,
    pm_parse, pm_parser_free, pm_parser_new, pm_parser_t,
};
use std::ffi::c_void;

/// A Prism token: its `pm_token_type_t` and byte range.
#[derive(Clone, Copy, Debug)]
pub struct PTok {
    pub t: u32,
    pub start: u32,
    pub end: u32,
}

#[repr(C)]
struct PmToken {
    type_: u32,
    start: *const u8,
    end: *const u8,
}

type LexCallback = unsafe extern "C" fn(*mut pm_parser_t, *mut PmToken, *mut c_void);

unsafe extern "C" {
    // Exported by prism (`include/prism/parser.h`) but not in the -sys
    // crate's allowlist.
    fn pm_parser_lex_callback_set(
        parser: *mut pm_parser_t,
        callback: LexCallback,
        data: *mut c_void,
    );
}

struct Collect {
    base: *const u8,
    out: Vec<PTok>,
}

unsafe extern "C" fn on_token(_parser: *mut pm_parser_t, tok: *mut PmToken, data: *mut c_void) {
    // SAFETY: `data` is the `Collect` passed to `pm_parser_lex_callback_set`
    // and `tok` points into the source buffer starting at `base`.
    unsafe {
        let c = &mut *(data as *mut Collect);
        let tok = &*tok;
        let start = tok.start.offset_from(c.base).max(0) as u32;
        let end = (tok.end.offset_from(c.base).max(0) as u32).max(start);
        c.out.push(PTok {
            t: tok.type_,
            start,
            end,
        });
    }
}

/// Every token Prism's lexer produces for `src`, in lexing order. With
/// `encoding_locked`, a magic comment does not change the encoding (UTF-8).
pub fn prism_lex(src: &[u8], encoding_locked: bool) -> Vec<PTok> {
    let mut c = Collect {
        base: src.as_ptr(),
        out: Vec::with_capacity(src.len() / 4 + 8),
    };
    // SAFETY: the parser borrows `src` and `c` only until it is freed below.
    unsafe {
        let options = pm_options_new();
        pm_options_encoding_locked_set(options, encoding_locked);
        let arena = pm_arena_new();
        let parser = pm_parser_new(arena, src.as_ptr(), src.len(), options);
        pm_parser_lex_callback_set(parser, on_token, &mut c as *mut Collect as *mut c_void);
        pm_parse(parser);
        pm_parser_free(parser);
        pm_arena_free(arena);
        pm_options_free(options);
    }
    c.out
}

/// The Parser type of a Prism token type (`TYPES`); `None` for the types
/// that are never emitted.
fn parser_kind(t: u32) -> Option<Kind> {
    use Kind::*;
    Some(match t {
        pt::AMPERSAND => tAMPER2,
        pt::AMPERSAND_AMPERSAND => tANDOP,
        pt::AMPERSAND_AMPERSAND_EQUAL => tOP_ASGN,
        pt::AMPERSAND_DOT => tANDDOT,
        pt::AMPERSAND_EQUAL => tOP_ASGN,
        pt::BACK_REFERENCE => tBACK_REF,
        pt::BACKTICK => tBACK_REF2,
        pt::BANG => tBANG,
        pt::BANG_EQUAL => tNEQ,
        pt::BANG_TILDE => tNMATCH,
        pt::BRACE_LEFT => tLCURLY,
        pt::BRACE_LEFT_ARGUMENT => tLBRACE_ARG,
        pt::BRACE_LEFT_HASH => tLBRACE,
        pt::BRACE_RIGHT => tRCURLY,
        pt::BRACKET_LEFT => tLBRACK2,
        pt::BRACKET_LEFT_ARRAY => tLBRACK,
        pt::BRACKET_LEFT_RIGHT => tAREF,
        pt::BRACKET_LEFT_RIGHT_EQUAL => tASET,
        pt::BRACKET_RIGHT => tRBRACK,
        pt::CARET => tCARET,
        pt::CARET_EQUAL => tOP_ASGN,
        pt::CHARACTER_LITERAL => tCHARACTER,
        pt::CLASS_VARIABLE => tCVAR,
        pt::COLON => tCOLON,
        pt::COLON_COLON => tCOLON2,
        pt::COMMA => tCOMMA,
        pt::COMMENT => tCOMMENT,
        pt::CONSTANT => tCONSTANT,
        pt::DOT => tDOT,
        pt::DOT_DOT => tDOT2,
        pt::DOT_DOT_DOT => tDOT3,
        pt::EMBDOC_BEGIN => tCOMMENT,
        pt::EMBEXPR_BEGIN => tSTRING_DBEG,
        pt::EMBEXPR_END => tSTRING_DEND,
        pt::EMBVAR => tSTRING_DVAR,
        pt::EQUAL => tEQL,
        pt::EQUAL_EQUAL => tEQ,
        pt::EQUAL_EQUAL_EQUAL => tEQQ,
        pt::EQUAL_GREATER => tASSOC,
        pt::EQUAL_TILDE => tMATCH,
        pt::FLOAT => tFLOAT,
        pt::FLOAT_IMAGINARY => tIMAGINARY,
        pt::FLOAT_RATIONAL => tRATIONAL,
        pt::FLOAT_RATIONAL_IMAGINARY => tIMAGINARY,
        pt::GLOBAL_VARIABLE => tGVAR,
        pt::GREATER => tGT,
        pt::GREATER_EQUAL => tGEQ,
        pt::GREATER_GREATER => tRSHFT,
        pt::GREATER_GREATER_EQUAL => tOP_ASGN,
        pt::HEREDOC_START => tSTRING_BEG,
        pt::HEREDOC_END => tSTRING_END,
        pt::IDENTIFIER => tIDENTIFIER,
        pt::INSTANCE_VARIABLE => tIVAR,
        pt::INTEGER => tINTEGER,
        pt::INTEGER_IMAGINARY => tIMAGINARY,
        pt::INTEGER_RATIONAL => tRATIONAL,
        pt::INTEGER_RATIONAL_IMAGINARY => tIMAGINARY,
        pt::KEYWORD_ALIAS => kALIAS,
        pt::KEYWORD_AND => kAND,
        pt::KEYWORD_BEGIN => kBEGIN,
        pt::KEYWORD_BEGIN_UPCASE => klBEGIN,
        pt::KEYWORD_BREAK => kBREAK,
        pt::KEYWORD_CASE => kCASE,
        pt::KEYWORD_CLASS => kCLASS,
        pt::KEYWORD_DEF => kDEF,
        pt::KEYWORD_DEFINED => kDEFINED,
        pt::KEYWORD_DO => kDO,
        pt::KEYWORD_DO_BLOCK => kDO_BLOCK,
        pt::KEYWORD_DO_LAMBDA => kDO_LAMBDA,
        pt::KEYWORD_DO_LOOP => kDO_COND,
        pt::KEYWORD_END => kEND,
        pt::KEYWORD_END_UPCASE => klEND,
        pt::KEYWORD_ENSURE => kENSURE,
        pt::KEYWORD_ELSE => kELSE,
        pt::KEYWORD_ELSIF => kELSIF,
        pt::KEYWORD_FALSE => kFALSE,
        pt::KEYWORD_FOR => kFOR,
        pt::KEYWORD_IF => kIF,
        pt::KEYWORD_IF_MODIFIER => kIF_MOD,
        pt::KEYWORD_IN => kIN,
        pt::KEYWORD_MODULE => kMODULE,
        pt::KEYWORD_NEXT => kNEXT,
        pt::KEYWORD_NIL => kNIL,
        pt::KEYWORD_NOT => kNOT,
        pt::KEYWORD_OR => kOR,
        pt::KEYWORD_REDO => kREDO,
        pt::KEYWORD_RESCUE => kRESCUE,
        pt::KEYWORD_RESCUE_MODIFIER => kRESCUE_MOD,
        pt::KEYWORD_RETRY => kRETRY,
        pt::KEYWORD_RETURN => kRETURN,
        pt::KEYWORD_SELF => kSELF,
        pt::KEYWORD_SUPER => kSUPER,
        pt::KEYWORD_THEN => kTHEN,
        pt::KEYWORD_TRUE => kTRUE,
        pt::KEYWORD_UNDEF => kUNDEF,
        pt::KEYWORD_UNLESS => kUNLESS,
        pt::KEYWORD_UNLESS_MODIFIER => kUNLESS_MOD,
        pt::KEYWORD_UNTIL => kUNTIL,
        pt::KEYWORD_UNTIL_MODIFIER => kUNTIL_MOD,
        pt::KEYWORD_WHEN => kWHEN,
        pt::KEYWORD_WHILE => kWHILE,
        pt::KEYWORD_WHILE_MODIFIER => kWHILE_MOD,
        pt::KEYWORD_YIELD => kYIELD,
        pt::KEYWORD___ENCODING__ => k__ENCODING__,
        pt::KEYWORD___FILE__ => k__FILE__,
        pt::KEYWORD___LINE__ => k__LINE__,
        pt::LABEL => tLABEL,
        pt::LABEL_END => tLABEL_END,
        pt::LAMBDA_BEGIN => tLAMBEG,
        pt::LESS => tLT,
        pt::LESS_EQUAL => tLEQ,
        pt::LESS_EQUAL_GREATER => tCMP,
        pt::LESS_LESS => tLSHFT,
        pt::LESS_LESS_EQUAL => tOP_ASGN,
        pt::METHOD_NAME => tFID,
        pt::MINUS => tMINUS,
        pt::MINUS_EQUAL => tOP_ASGN,
        pt::MINUS_GREATER => tLAMBDA,
        pt::NEWLINE => tNL,
        pt::NEWLINE_TERMINATOR => tNL,
        pt::NUMBERED_REFERENCE => tNTH_REF,
        pt::PARENTHESIS_LEFT => tLPAREN2,
        pt::PARENTHESIS_LEFT_GROUPING => tLPAREN,
        pt::PARENTHESIS_LEFT_PARENTHESES => tLPAREN_ARG,
        pt::PARENTHESIS_RIGHT => tRPAREN,
        pt::PERCENT => tPERCENT,
        pt::PERCENT_EQUAL => tOP_ASGN,
        pt::PERCENT_LOWER_I => tQSYMBOLS_BEG,
        pt::PERCENT_LOWER_W => tQWORDS_BEG,
        pt::PERCENT_UPPER_I => tSYMBOLS_BEG,
        pt::PERCENT_UPPER_W => tWORDS_BEG,
        pt::PERCENT_LOWER_X => tXSTRING_BEG,
        pt::PLUS => tPLUS,
        pt::PLUS_EQUAL => tOP_ASGN,
        pt::PIPE_EQUAL => tOP_ASGN,
        pt::PIPE => tPIPE,
        pt::PIPE_PIPE => tOROP,
        pt::PIPE_PIPE_EQUAL => tOP_ASGN,
        pt::QUESTION_MARK => tEH,
        pt::REGEXP_BEGIN => tREGEXP_BEG,
        pt::REGEXP_END => tSTRING_END,
        pt::SEMICOLON => tSEMI,
        pt::SLASH => tDIVIDE,
        pt::SLASH_EQUAL => tOP_ASGN,
        pt::STAR => tSTAR2,
        pt::STAR_EQUAL => tOP_ASGN,
        pt::STAR_STAR => tPOW,
        pt::STAR_STAR_EQUAL => tOP_ASGN,
        pt::STRING_BEGIN => tSTRING_BEG,
        pt::STRING_CONTENT => tSTRING_CONTENT,
        pt::STRING_END => tSTRING_END,
        pt::SYMBOL_BEGIN => tSYMBEG,
        pt::TILDE => tTILDE,
        pt::UAMPERSAND => tAMPER,
        pt::UCOLON_COLON => tCOLON3,
        pt::UDOT_DOT => tBDOT2,
        pt::UDOT_DOT_DOT => tBDOT3,
        pt::UMINUS => tUMINUS,
        pt::UMINUS_NUM => tUNARY_NUM,
        pt::UPLUS => tUPLUS,
        pt::USTAR => tSTAR,
        pt::USTAR_STAR => tDSTAR,
        pt::WORDS_SEP => tSPACE,
        pt::WORDS_SEP_IMPLICIT => tSPACE,
        pt::XSTRING_BEGIN => tXSTRING_BEG,
        _ => return None,
    })
}

struct Heredoc {
    identifier: Vec<u8>,
    common_whitespace: u64,
}

/// Line numbers of byte offsets (Prism's `start_line`, `start_column == 0`).
struct Lines {
    starts: Vec<u32>,
}

impl Lines {
    fn new(src: &[u8]) -> Lines {
        let mut starts = vec![0];
        starts.extend(
            src.iter()
                .enumerate()
                .filter(|(_, b)| **b == b'\n')
                .map(|(i, _)| i as u32 + 1),
        );
        Lines { starts }
    }
    fn line(&self, off: u32) -> usize {
        self.starts.partition_point(|&s| s <= off)
    }
    fn at_column_zero(&self, off: u32) -> bool {
        self.starts.binary_search(&off).is_ok()
    }
}

fn val(_src: &[u8], t: &PTok) -> std::ops::Range<usize> {
    t.start as usize..t.end as usize
}

fn owned(v: Vec<u8>) -> Text {
    Text::Owned(v.into_boxed_slice())
}

/// What the Parser gem's lexer needs from the AST.
pub struct Whitequark {
    /// Sorted offsets (into the lexed source) of local variable reads:
    /// after one the lexer is in `expr_end`, not `expr_arg`.
    pub lvar_reads: Vec<u32>,
}

/// `PrismLexer#to_a`. Offsets are into `src`, the source Prism lexed.
///
/// With `whitequark`, two placements of `tNL` follow the Parser gem's lexer
/// instead (see `docs/tokens.md`): a newline deferred past comments comes
/// out at the first empty line between them, and the newline of a line that
/// opens a heredoc and ends in a method name or constant sits after the
/// heredoc's body; and the newline after `def m(a, ...)` is not ignored.
pub fn translate(src: &[u8], lexed: &[PTok], whitequark: Option<&Whitequark>) -> Vec<Token> {
    let line_tab = Lines::new(src);
    let mut tokens: Vec<Token> = Vec::with_capacity(lexed.len());
    let length = lexed.len();
    let mut index = 0;
    let mut heredoc_stack: Vec<Heredoc> = Vec::new();
    let mut quote_stack: Vec<Vec<u8>> = Vec::new();
    let mut comment_newline_location: Option<(u32, u32)> = None;
    // End of the last heredoc body lexed (whitequark placement of tNL).
    let mut last_heredoc_end: u32 = 0;
    let push = |tokens: &mut Vec<Token>, kind: Kind, text: Text, loc: (u32, u32)| {
        tokens.push(Token {
            kind,
            begin: loc.0 as usize,
            end: loc.1 as usize,
            text,
        });
    };

    while index < length {
        let token = lexed[index];
        index += 1;
        // Prism ignores the newline after `def m(a, ...)`; Parser does not
        // (it does after `def m(...)`).
        let forwarding_def_newline = whitequark.is_some() && token.t == pt::IGNORED_NEWLINE && {
            // A trailing comment may sit between `)` and the newline.
            let k = if index >= 2 && lexed[index - 2].t == pt::COMMENT {
                index - 1
            } else {
                index
            };
            k >= 4
                && lexed[k - 2].t == pt::PARENTHESIS_RIGHT
                && lexed[k - 3].t == pt::UDOT_DOT_DOT
                && lexed[k - 4].t == pt::COMMA
        };
        if !forwarding_def_newline && matches!(token.t, pt::IGNORED_NEWLINE | pt::__END__ | pt::EOF)
        {
            continue;
        }
        let Some(mut kind) = (if forwarding_def_newline {
            Some(Kind::tNL)
        } else {
            parser_kind(token.t)
        }) else {
            continue;
        };
        let value = &src[val(src, &token)];
        let mut text = Text::Slice(token.start, token.end);
        let mut location = (token.start, token.end);

        if let Some(loc) = comment_newline_location {
            // Parser's lexer emits the newline at the first empty line in a
            // run of comments.
            let empty_line_before = || {
                // The lexer resumes after the bodies of the newline's
                // heredocs, whose empty lines do not count.
                let prev_end = tokens.last().map_or(0, |t| t.end);
                let from = if last_heredoc_end as usize > prev_end {
                    last_heredoc_end as usize - 1
                } else {
                    prev_end
                };
                src[from.min(token.start as usize)..token.start as usize]
                    .windows(2)
                    .any(|w| w == b"\n\n")
            };
            // Its lookahead also stops at an `=begin` line and at a comment
            // that ends the file without a newline.
            if kind != Kind::tCOMMENT
                || (whitequark.is_some()
                    && (empty_line_before()
                        || token.t == pt::EMBDOC_BEGIN
                        || token.end as usize == src.len()))
            {
                push(&mut tokens, Kind::tNL, Text::Nil, loc);
                comment_newline_location = None;
            }
        }
        if token.t == pt::HEREDOC_END {
            last_heredoc_end = last_heredoc_end.max(token.end);
        }

        match kind {
            Kind::tCHARACTER => {
                let v = value.strip_prefix(b"?").unwrap_or(value);
                text = owned(unescape_string(v, b"?"));
            }
            Kind::tCOMMENT => {
                if token.t == pt::EMBDOC_BEGIN {
                    while !(lexed.get(index).is_some_and(|n| n.t == pt::EMBDOC_END))
                        && index + 1 < length
                    {
                        index += 1;
                    }
                    if let Some(next) = lexed.get(index) {
                        text = Text::Slice(token.start, next.end);
                        location = (token.start, next.end);
                        // Parser's range for an `=end` line that ends the
                        // file without a newline ends two characters past it.
                        if whitequark.is_some()
                            && next.end as usize == src.len()
                            && !src.ends_with(b"\n")
                        {
                            location.1 += 2;
                        }
                    }
                    index += 1;
                } else {
                    // Parser keeps a CR before the newline (a raw `\r\r\n`).
                    let ch = if whitequark.is_some() {
                        value.strip_suffix(b"\n").unwrap_or(value)
                    } else {
                        chomp(value)
                    };
                    if ch.len() != value.len() {
                        text = Text::Slice(token.start, token.start + ch.len() as u32);
                        location = (token.start, token.end - 1);
                    }
                }
            }
            Kind::tNL => {
                if lexed.get(index).is_some_and(|n| n.t == pt::COMMENT)
                    || (whitequark.is_some()
                        // The lexer resumes after the bodies of the line's heredocs.
                        && comment_after_blank_lines(src, token.end.max(last_heredoc_end) as usize))
                {
                    comment_newline_location = Some(location);
                    continue;
                }
                text = Text::Nil;
                // Parser's lexer looks past the heredoc bodies for a leading
                // `.` after a bare word, and reports the newline there.
                if let Some(wq) = whitequark
                    && last_heredoc_end > token.start
                    && src[last_heredoc_end as usize - 1] == b'\n'
                    && tokens.last().is_some_and(|t| match t.kind {
                        Kind::tCONSTANT | Kind::tFID => true,
                        Kind::tIDENTIFIER => {
                            wq.lvar_reads.binary_search(&(t.begin as u32)).is_err()
                        }
                        _ => false,
                    })
                {
                    location = (last_heredoc_end - 1, last_heredoc_end);
                }
            }
            Kind::tFLOAT | Kind::tIMAGINARY | Kind::tRATIONAL => {
                // Parser's lexer splits a leading `+` off every number.
                if whitequark.is_some() && value.starts_with(b"+") {
                    push(
                        &mut tokens,
                        Kind::tUNARY_NUM,
                        Text::Slice(token.start, token.start + 1),
                        (token.start, token.start + 1),
                    );
                    location = (token.start + 1, token.end);
                }
                text = owned(
                    match kind {
                        Kind::tFLOAT => float_text(value),
                        Kind::tIMAGINARY => imaginary_text(value),
                        _ => rational_text(value),
                    }
                    .into_bytes(),
                );
            }
            Kind::tUPLUS => {
                // `+ 1`: Parser's lexer reads a unary plus before a number as
                // part of the number.
                if whitequark.is_some()
                    && lexed.get(index).is_some_and(|n| {
                        matches!(
                            n.t,
                            pt::INTEGER
                                | pt::INTEGER_RATIONAL
                                | pt::INTEGER_IMAGINARY
                                | pt::INTEGER_RATIONAL_IMAGINARY
                                | pt::FLOAT
                                | pt::FLOAT_RATIONAL
                                | pt::FLOAT_IMAGINARY
                                | pt::FLOAT_RATIONAL_IMAGINARY
                        )
                    })
                {
                    kind = Kind::tUNARY_NUM;
                }
            }
            Kind::tINTEGER => {
                if value.starts_with(b"+") {
                    push(
                        &mut tokens,
                        Kind::tUNARY_NUM,
                        Text::Slice(token.start, token.start + 1),
                        (token.start, token.start + 1),
                    );
                    location = (token.start + 1, token.end);
                }
                text = owned(integer_text(value).into_bytes());
            }
            Kind::tLABEL | Kind::tLABEL_END => {
                if value.ends_with(b":") {
                    text = Text::Slice(token.start, token.end - 1);
                }
            }
            Kind::tNTH_REF => {
                text = owned(integer_text(value.strip_prefix(b"$").unwrap_or(value)).into_bytes())
            }
            Kind::tOP_ASGN => {
                if value.ends_with(b"=") {
                    text = Text::Slice(token.start, token.end - 1);
                }
            }
            Kind::tSPACE => {
                location = (
                    token.start,
                    token.start + percent_array_leading_whitespace(value) as u32,
                );
                text = Text::Nil;
            }
            Kind::tSTRING_BEG => {
                let next = lexed.get(index).copied();
                let next_next = lexed.get(index + 1).copied();
                let basic_quotes = value == b"\"" || value == b"'";
                if basic_quotes && next.is_some_and(|n| n.t == pt::STRING_END) {
                    let next = next.unwrap();
                    kind = Kind::tSTRING;
                    text = owned(Vec::new());
                    location = (token.start, next.end);
                    index += 1;
                } else if value.starts_with(b"'")
                    || value.starts_with(b"\"")
                    || value.starts_with(b"%")
                {
                    if let (Some(n), Some(nn)) = (next, next_next)
                        && n.t == pt::STRING_CONTENT
                        && nn.t == pt::STRING_END
                    {
                        let string_value = &src[val(src, &n)];
                        if simplify_string(string_value, value) {
                            let v = if percent_array(value) {
                                percent_array_unescape(string_value)
                            } else {
                                unescape_string(string_value, value)
                            };
                            index += 2;
                            push(&mut tokens, Kind::tSTRING, owned(v), (token.start, nn.end));
                            continue;
                        }
                    }
                    quote_stack.push(value.to_vec());
                } else if token.t == pt::HEREDOC_START {
                    let dash = matches!(value.get(2), Some(b'-' | b'~'));
                    let quote = if dash { value.get(3) } else { value.get(2) }.copied();
                    let heredoc_type = if dash { value[2] } else { 0 };
                    let mut ident = &value[value.len().min(2)..];
                    if matches!(ident.first(), Some(b'-' | b'~')) {
                        ident = &ident[1..];
                    }
                    if matches!(ident.first(), Some(b'"' | b'\'' | b'`')) {
                        ident = &ident[1..];
                    }
                    if matches!(ident.last(), Some(b'"' | b'\'' | b'`')) {
                        ident = &ident[..ident.len() - 1];
                    }
                    let mut heredoc = Heredoc {
                        identifier: ident.to_vec(),
                        common_whitespace: 0,
                    };
                    if quote == Some(b'`') {
                        kind = Kind::tXSTRING_BEG;
                    }
                    if heredoc_type == b'~' {
                        heredoc.common_whitespace =
                            calculate_heredoc_whitespace(src, &line_tab, lexed, index);
                    }
                    let v = match quote {
                        Some(q @ (b'\'' | b'"' | b'`')) => vec![b'<', b'<', q],
                        _ => b"<<\"".to_vec(),
                    };
                    text = owned(v.clone());
                    heredoc_stack.push(heredoc);
                    quote_stack.push(v);
                }
            }
            Kind::tSTRING_CONTENT => {
                let quote: Vec<u8> = quote_stack.last().cloned().unwrap_or_default();
                let is_percent_array = percent_array(&quote);
                let n_lines = lines_of(value);
                if n_lines == 1 {
                    let mut current_string: Vec<u8> = Vec::new();
                    let mut current_length: u32 = 0;
                    let start_offset = token.start;
                    let mut token = token;
                    // `value` keeps its last assignment between iterations,
                    // as in the original.
                    let mut cur_value: Vec<u8> = value.to_vec();
                    while token.t == pt::STRING_CONTENT {
                        let tv = &src[val(src, &token)];
                        current_length += token.end - token.start;
                        let prev_token = if index >= 2 {
                            lexed.get(index - 2)
                        } else {
                            None
                        };
                        let is_first_token_on_line = prev_token
                            .is_some_and(|p| line_tab.line(token.start) != line_tab.line(p.start));
                        let not_nested = heredoc_stack.len() == 1;
                        if is_percent_array {
                            cur_value = percent_array_unescape(tv);
                        } else if is_first_token_on_line
                            && not_nested
                            && heredoc_stack
                                .last()
                                .is_some_and(|h| h.common_whitespace > 0)
                        {
                            let h = heredoc_stack.last().unwrap();
                            cur_value = trim_heredoc_whitespace(tv, h.common_whitespace).to_vec();
                        }
                        current_string.extend(unescape_string(&cur_value, &quote));
                        let relevant_backslash_count =
                            if quote.starts_with(b"%W") || quote.starts_with(b"%I") {
                                0
                            } else {
                                first_backslash_run_before_newline(tv)
                            };
                        if relevant_backslash_count % 2 == 0 || !interpolation(&quote) {
                            push(
                                &mut tokens,
                                Kind::tSTRING_CONTENT,
                                owned(current_string),
                                (start_offset, start_offset + current_length),
                            );
                            break;
                        }
                        let Some(&next) = lexed.get(index) else {
                            break;
                        };
                        token = next;
                        index += 1;
                    }
                } else {
                    let mut current_line: Vec<u8> = Vec::new();
                    let mut adjustment: u32 = 0;
                    let mut start_offset = token.start;
                    let is_interpolation = interpolation(&quote);
                    for (i, line) in lines(value).enumerate() {
                        let chomped = chomp(line);
                        let backslash_count =
                            chomped.iter().rev().take_while(|&&b| b == b'\\').count();
                        let emit =
                            if backslash_count % 2 == 1 && (is_interpolation || is_percent_array) {
                                if is_percent_array {
                                    current_line.extend(percent_array_unescape(line));
                                    adjustment += 1;
                                } else {
                                    current_line.extend_from_slice(&chomped[..chomped.len() - 1]);
                                    adjustment += 2;
                                }
                                i == n_lines - 1
                            } else {
                                current_line.extend_from_slice(line);
                                true
                            };
                        if emit {
                            let end_offset = start_offset + current_line.len() as u32 + adjustment;
                            push(
                                &mut tokens,
                                Kind::tSTRING_CONTENT,
                                owned(unescape_string(&current_line, &quote)),
                                (start_offset, end_offset),
                            );
                            start_offset = end_offset;
                            current_line.clear();
                            adjustment = 0;
                        }
                    }
                }
                continue;
            }
            Kind::tSTRING_DVAR => text = Text::Nil,
            Kind::tSTRING_END => {
                if token.t == pt::HEREDOC_END && value.ends_with(b"\n") {
                    let newline_length = if value.ends_with(b"\r\n") { 2 } else { 1 };
                    if let Some(h) = heredoc_stack.pop() {
                        text = owned(h.identifier);
                    }
                    location = (token.start, token.end - newline_length);
                } else if token.t == pt::REGEXP_END {
                    let n = first_char_len(value);
                    text = Text::Slice(token.start, token.start + n as u32);
                    location = (token.start, token.start + 1);
                }
                quote_stack.pop();
            }
            Kind::tSYMBEG => {
                let next = lexed.get(index).copied();
                match next {
                    Some(n)
                        if !matches!(
                            n.t,
                            pt::STRING_CONTENT | pt::EMBEXPR_BEGIN | pt::EMBVAR | pt::STRING_END
                        ) =>
                    {
                        kind = Kind::tSYMBOL;
                        let nv = &src[val(src, &n)];
                        text = match nv {
                            b"~@" => owned(b"~".to_vec()),
                            b"!@" => owned(b"!".to_vec()),
                            _ => Text::Slice(n.start, n.end),
                        };
                        location = (token.start, n.end);
                        index += 1;
                    }
                    _ => quote_stack.push(value.to_vec()),
                }
            }
            Kind::tFID => {
                if tokens.last().is_some_and(|t| t.kind == Kind::kDEF) {
                    kind = Kind::tIDENTIFIER;
                }
            }
            Kind::tXSTRING_BEG | Kind::tREGEXP_BEG => quote_stack.push(value.to_vec()),
            Kind::tSYMBOLS_BEG | Kind::tQSYMBOLS_BEG | Kind::tWORDS_BEG | Kind::tQWORDS_BEG => {
                if lexed
                    .get(index)
                    .is_some_and(|n| matches!(n.t, pt::WORDS_SEP | pt::WORDS_SEP_IMPLICIT))
                {
                    index += 1;
                }
                quote_stack.push(value.to_vec());
            }
            _ => {}
        }

        push(&mut tokens, kind, text, location);

        if token.t == pt::REGEXP_END {
            push(
                &mut tokens,
                Kind::tREGEXP_OPT,
                Text::Slice(token.start + 1, token.end.max(token.start + 1)),
                (token.start + 1, token.end.max(token.start + 1)),
            );
        }
    }

    if let Some(loc) = comment_newline_location {
        push(&mut tokens, Kind::tNL, Text::Nil, loc);
    }
    tokens
}

/// Whether the lines after a newline ending at `p` are whitespace-only (not
/// empty) up to one that starts with a comment: Parser's lexer then emits the
/// newline after that comment, as it does for a comment on the next line.
fn comment_after_blank_lines(src: &[u8], mut p: usize) -> bool {
    loop {
        let line_end = src[p..].iter().position(|&b| b == b'\n').map(|i| p + i);
        let line = &src[p..line_end.unwrap_or(src.len())];
        if line.is_empty() {
            return false;
        }
        let rest = &line[line
            .iter()
            .take_while(|&&b| matches!(b, b' ' | b'\t' | 0x0b | 0x0c | b'\r'))
            .count()..];
        if !rest.is_empty() {
            return rest[0] == b'#';
        }
        match line_end {
            Some(e) => p = e + 1,
            None => return false,
        }
    }
}

/// `string.lines.count`.
fn lines_of(s: &[u8]) -> usize {
    lines(s).count()
}

/// Length of the first character of `s` (`value[0]`).
fn first_char_len(s: &[u8]) -> usize {
    match s.first() {
        None => 0,
        Some(&b) if b < 0x80 => 1,
        Some(_) => {
            1 + s[1..]
                .iter()
                .take(3)
                .take_while(|&&b| (b & 0xC0) == 0x80)
                .count()
        }
    }
}

/// `token.value[/(\\{1,})\n/, 1]&.length || 0`.
fn first_backslash_run_before_newline(s: &[u8]) -> usize {
    let mut i = 0;
    while i < s.len() {
        if s[i] == b'\\' {
            let n = s[i..].iter().take_while(|&&b| b == b'\\').count();
            if s.get(i + n) == Some(&b'\n') {
                return n;
            }
            i += n;
        } else {
            i += 1;
        }
    }
    0
}

/// `calculate_heredoc_whitespace(heredoc_token_index)`. `u64::MAX` stands
/// for `Float::MAX` (no content line).
fn calculate_heredoc_whitespace(src: &[u8], lines: &Lines, lexed: &[PTok], start: usize) -> u64 {
    let mut i = start;
    let mut nesting_level: i64 = 0;
    let mut previous_line: Option<usize> = None;
    let mut result = u64::MAX;
    while let Some(&next_token) = lexed.get(i) {
        i += 1;
        let next_next_token = lexed.get(i);
        let first_token_on_line = lines.at_column_zero(next_token.start);
        match next_token.t {
            pt::HEREDOC_START | pt::EMBEXPR_BEGIN => {
                if nesting_level == 0 && first_token_on_line {
                    result = 0;
                }
                nesting_level += 1;
            }
            pt::HEREDOC_END | pt::EMBEXPR_END => {
                nesting_level -= 1;
                if nesting_level == -1 {
                    break;
                }
            }
            pt::STRING_CONTENT if nesting_level == 0 && first_token_on_line => {
                let v = &src[val(src, &next_token)];
                let mut common_whitespace: u64 = 0;
                for &c in v.iter().take_while(|&&b| is_space(b)) {
                    if c == b'\t' {
                        common_whitespace = (common_whitespace / 8 + 1) * 8;
                    } else {
                        common_whitespace += 1;
                    }
                }
                let line = lines.line(next_token.start);
                let is_first_token_on_line = previous_line != Some(line);
                let char_len = v.iter().filter(|&&b| (b & 0xC0) != 0x80).count() as u64;
                let whitespace_only = common_whitespace == char_len
                    && next_next_token.map(|n| lines.line(n.start)) != Some(line);
                if is_first_token_on_line && !whitespace_only && common_whitespace < result {
                    result = common_whitespace;
                    previous_line = Some(line);
                }
            }
            _ => {}
        }
    }
    result
}
