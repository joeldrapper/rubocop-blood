// Runs Prism's lexer over a file and returns its tokens as flat records of
// type, start, end and lex state, for src/tokens/lex.blood.
#include <stdlib.h>
#include <string.h>
#include "prism.h"
#include "prism/internal/parser.h"

typedef struct { uint32_t type, start, end, state; } rn_token_t;

typedef struct {
    const uint8_t *base;
    rn_token_t *data;
    size_t size, capacity;
} rn_lex_t;

static void on_token(pm_parser_t *parser, pm_token_t *token, void *data) {
    rn_lex_t *l = data;
    if (l->size == l->capacity) {
        l->capacity *= 2;
        l->data = realloc(l->data, l->capacity * sizeof(rn_token_t));
        if (l->data == NULL) abort();
    }
    ptrdiff_t start = token->start - l->base;
    ptrdiff_t end = token->end - l->base;
    if (start < 0) start = 0;
    if (end < start) end = start;
    l->data[l->size++] = (rn_token_t) { token->type, (uint32_t) start, (uint32_t) end, (uint32_t) parser->lex_state };
}

// Every token Prism's lexer produces for the source, in lexing order. With
// encoding_locked, a magic comment does not change the encoding (UTF-8).
void *rn_lex_new(const uint8_t *source, size_t length, int32_t encoding_locked) {
    if (length == 0) source = (const uint8_t *) "";
    rn_lex_t *l = malloc(sizeof(rn_lex_t));
    if (l == NULL) abort();
    l->base = source;
    l->size = 0;
    l->capacity = length / 4 + 8;
    l->data = malloc(l->capacity * sizeof(rn_token_t));
    if (l->data == NULL) abort();
    pm_options_t *options = pm_options_new();
    pm_options_encoding_locked_set(options, encoding_locked != 0);
    pm_arena_t *arena = pm_arena_new();
    pm_parser_t *parser = pm_parser_new(arena, source, length, options);
    pm_parser_lex_callback_set(parser, on_token, l);
    pm_parse(parser);
    pm_parser_free(parser);
    pm_arena_free(arena);
    pm_options_free(options);
    return l;
}

uint64_t rn_lex_count(const void *handle) {
    return ((const rn_lex_t *) handle)->size;
}

// Copies the records into out (rn_lex_count of them) and frees the handle.
void rn_lex_take(void *handle, rn_token_t *out) {
    rn_lex_t *l = handle;
    if (l->size > 0) memcpy(out, l->data, l->size * sizeof(rn_token_t));
    free(l->data);
    free(l);
}
