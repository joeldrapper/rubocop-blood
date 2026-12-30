/* libyaml's event stream as flat arrays, so that Blood reads it without
 * mirroring C structs. A whole stream is parsed at once; a syntax error ends
 * the events with one more record that carries it. */
#include <yaml.h>
#include <stdint.h>
#include <stdlib.h>
#include <string.h>

/* Words of one event: kind (libyaml's yaml_event_type_t, or RN_ERROR), line,
 * column (0-based; an error's context mark), quoted, then the offset and
 * length in the byte buffer of the anchor, the tag and the value. */
#define RN_WORDS 10
#define RN_ERROR 255
#define RN_NONE UINT32_MAX

typedef struct {
    uint32_t *words;
    size_t nwords, cwords;
    uint8_t *bytes;
    size_t nbytes, cbytes;
} rn_yaml;

static void rn_yaml_oom(void) { abort(); }

static void put_bytes(rn_yaml *y, const void *p, size_t n) {
    if (y->nbytes + n > y->cbytes) {
        size_t c = y->cbytes ? y->cbytes * 2 : 4096;
        while (c < y->nbytes + n) c *= 2;
        y->bytes = realloc(y->bytes, c);
        if (!y->bytes) rn_yaml_oom();
        y->cbytes = c;
    }
    if (n) memcpy(y->bytes + y->nbytes, p, n);
    y->nbytes += n;
}

static void put_string(rn_yaml *y, uint32_t *slot, const void *p, size_t n) {
    if (!p) {
        slot[0] = 0;
        slot[1] = RN_NONE;
        return;
    }
    slot[0] = (uint32_t) y->nbytes;
    slot[1] = (uint32_t) n;
    put_bytes(y, p, n);
}

static void put_text(rn_yaml *y, uint32_t *slot, const yaml_char_t *p) {
    put_string(y, slot, p, p ? strlen((const char *) p) : 0);
}

static uint32_t *record(rn_yaml *y) {
    if (y->nwords + RN_WORDS > y->cwords) {
        size_t c = y->cwords ? y->cwords * 2 : 1024;
        y->words = realloc(y->words, c * sizeof(uint32_t));
        if (!y->words) rn_yaml_oom();
        y->cwords = c;
    }
    uint32_t *r = y->words + y->nwords;
    y->nwords += RN_WORDS;
    memset(r, 0, RN_WORDS * sizeof(uint32_t));
    r[5] = r[7] = r[9] = RN_NONE;
    return r;
}

void *rn_yaml_parse(const uint8_t *input, size_t length) {
    rn_yaml *y = calloc(1, sizeof(rn_yaml));
    yaml_parser_t parser;
    if (!y || !yaml_parser_initialize(&parser)) rn_yaml_oom();
    /* Psych presets UTF-8 for a UTF-8 string. */
    yaml_parser_set_encoding(&parser, YAML_UTF8_ENCODING);
    yaml_parser_set_input_string(&parser, length ? input : (const uint8_t *) "", length);
    for (;;) {
        yaml_event_t event;
        if (!yaml_parser_parse(&parser, &event)) {
            uint32_t *r = record(y);
            r[0] = RN_ERROR;
            r[1] = (uint32_t) parser.context_mark.line;
            r[2] = (uint32_t) parser.context_mark.column;
            /* The value is "<problem> <context>", whichever there are. */
            uint32_t from = (uint32_t) y->nbytes;
            if (parser.problem) put_bytes(y, parser.problem, strlen(parser.problem));
            if (parser.problem && parser.context) put_bytes(y, " ", 1);
            if (parser.context) put_bytes(y, parser.context, strlen(parser.context));
            r[8] = from;
            r[9] = (uint32_t) y->nbytes - from;
            break;
        }
        uint32_t *r = record(y);
        r[0] = (uint32_t) event.type;
        r[1] = (uint32_t) event.start_mark.line;
        r[2] = (uint32_t) event.start_mark.column;
        switch (event.type) {
        case YAML_ALIAS_EVENT:
            put_text(y, r + 4, event.data.alias.anchor);
            break;
        case YAML_SCALAR_EVENT:
            r[3] = event.data.scalar.quoted_implicit != 0;
            put_text(y, r + 4, event.data.scalar.anchor);
            put_text(y, r + 6, event.data.scalar.tag);
            put_string(y, r + 8, event.data.scalar.value, event.data.scalar.length);
            break;
        case YAML_SEQUENCE_START_EVENT:
            put_text(y, r + 4, event.data.sequence_start.anchor);
            put_text(y, r + 6, event.data.sequence_start.tag);
            break;
        case YAML_MAPPING_START_EVENT:
            put_text(y, r + 4, event.data.mapping_start.anchor);
            put_text(y, r + 6, event.data.mapping_start.tag);
            break;
        default:
            break;
        }
        yaml_event_type_t type = event.type;
        yaml_event_delete(&event);
        if (type == YAML_STREAM_END_EVENT || type == YAML_NO_EVENT) break;
    }
    yaml_parser_delete(&parser);
    return y;
}

/* The number of words and of bytes. */
void rn_yaml_sizes(void *handle, uint32_t *out, size_t count) {
    rn_yaml *y = handle;
    if (count < 2) return;
    out[0] = (uint32_t) y->nwords;
    out[1] = (uint32_t) y->nbytes;
}

/* Copies both arrays out and frees the parse. */
void rn_yaml_take(void *handle, uint32_t *words, size_t nwords, uint8_t *bytes, size_t nbytes) {
    rn_yaml *y = handle;
    if (nwords && nwords == y->nwords) memcpy(words, y->words, nwords * sizeof(uint32_t));
    if (nbytes && nbytes == y->nbytes) memcpy(bytes, y->bytes, nbytes);
    free(y->words);
    free(y->bytes);
    free(y);
}
