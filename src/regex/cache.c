/* Compiled Oniguruma regexes, kept for the life of the process and shared by
 * every thread. A lookup is one hash and one atomic load; only a first use
 * takes the lock. */
#include "oniguruma.h"
#include <pthread.h>
#include <stdatomic.h>
#include <stdint.h>
#include <stdlib.h>
#include <string.h>

typedef struct entry {
    struct entry *next;
    uint64_t hash;
    regex_t *regex; /* NULL: the source does not compile */
    size_t length;
    int64_t options;
    char error[ONIG_MAX_ERROR_MESSAGE_LEN];
    uint8_t source[];
} entry;

#define BUCKETS 4096
static _Atomic(entry *) table[BUCKETS];
static pthread_mutex_t lock = PTHREAD_MUTEX_INITIALIZER;
static int ready;

static uint64_t hash_of(const uint8_t *source, size_t length, int64_t options) {
    uint64_t h = 0x9e3779b97f4a7c15u ^ (uint64_t) options ^ length;
    while (length >= 8) {
        uint64_t w;
        memcpy(&w, source, 8);
        h = (h ^ w) * 0xff51afd7ed558ccdu;
        h ^= h >> 32;
        source += 8;
        length -= 8;
    }
    uint64_t w = 0;
    memcpy(&w, source, length);
    h = (h ^ w) * 0xff51afd7ed558ccdu;
    return h ^ (h >> 32);
}

static entry *find(uint64_t hash, const uint8_t *source, size_t length, int64_t options) {
    entry *e = atomic_load_explicit(&table[hash % BUCKETS], memory_order_acquire);
    for (; e; e = e->next) {
        if (e->hash == hash && e->length == length && e->options == options && !memcmp(e->source, source, length)) return e;
    }
    return NULL;
}

/* The entry for a source and its options, or 0 when it is new. */
uint64_t rn_regex_find(const uint8_t *source, size_t length, int64_t options) {
    return (uint64_t) (uintptr_t) find(hash_of(source, length, options), source, length, options);
}

/* Compiles a translated source under the key it came from. */
uint64_t rn_regex_add(const uint8_t *source, size_t length, int64_t options, const uint8_t *translated, size_t translated_length) {
    uint64_t hash = hash_of(source, length, options);
    pthread_mutex_lock(&lock);
    if (!ready) {
        OnigEncoding encodings[] = { ONIG_ENCODING_UTF8 };
        onig_initialize(encodings, 1);
        ready = 1;
    }
    entry *e = find(hash, source, length, options);
    if (!e && (e = calloc(1, sizeof(entry) + length))) {
        e->hash = hash;
        e->length = length;
        e->options = options;
        memcpy(e->source, source, length);
        OnigOptionType flags = ONIG_OPTION_NONE;
        if (options & 1) flags |= ONIG_OPTION_IGNORECASE;
        if (options & 2) flags |= ONIG_OPTION_EXTEND;
        if (options & 4) flags |= ONIG_OPTION_MULTILINE;
        OnigErrorInfo info;
        int code = onig_new(&e->regex, translated, translated + translated_length, flags, ONIG_ENCODING_UTF8, ONIG_SYNTAX_RUBY, &info);
        if (code != ONIG_NORMAL) {
            e->regex = NULL;
            onig_error_code_to_str((OnigUChar *) e->error, code, &info);
        }
        e->next = atomic_load_explicit(&table[hash % BUCKETS], memory_order_relaxed);
        atomic_store_explicit(&table[hash % BUCKETS], e, memory_order_release);
    }
    pthread_mutex_unlock(&lock);
    return (uint64_t) (uintptr_t) e;
}

/* Copies the compile error out; its length is 0 when the source compiled. */
size_t rn_regex_error(uint64_t handle, uint8_t *out, size_t capacity) {
    entry *e = (entry *) (uintptr_t) handle;
    size_t length = e->regex ? 0 : strlen(e->error);
    if (length > capacity) length = capacity;
    memcpy(out, e->error, length);
    return length;
}

int32_t rn_regex_groups(uint64_t handle) { return onig_number_of_captures(((entry *) (uintptr_t) handle)->regex); }

/* The number of a named group, or a negative code. */
int32_t rn_regex_name(uint64_t handle, const uint8_t *name, size_t length) {
    return onig_name_to_backref_number(((entry *) (uintptr_t) handle)->regex, name, name + length, NULL);
}

/* Searches from a byte offset, writing the span of each group (-1 where it
 * did not take part). Returns whether it matched. */
int32_t rn_regex_search(uint64_t handle, const uint8_t *text, size_t length, uint64_t from, uint64_t range, int64_t *spans, size_t count) {
    regex_t *regex = ((entry *) (uintptr_t) handle)->regex;
    if (!regex) return 0;
    if (count == 0) return onig_search(regex, text, text + length, text + from, text + range, NULL, ONIG_OPTION_NONE) >= 0;
    static _Thread_local OnigRegion *region;
    if (!region) region = onig_region_new();
    if (onig_search(regex, text, text + length, text + from, text + range, region, ONIG_OPTION_NONE) < 0) return 0;
    for (size_t i = 0; i + 1 < count; i += 2) {
        int in = (int) (i / 2) < region->num_regs;
        spans[i] = in ? region->beg[i / 2] : -1;
        spans[i + 1] = in ? region->end[i / 2] : -1;
    }
    return 1;
}
