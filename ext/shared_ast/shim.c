#include <ruby.h>
#include <unistd.h>
#include <sys/mman.h>
#include <sys/stat.h>
#include "exports.h"

// Generic adapter to the Ruby C API. No knowledge of RuboCop node shapes.
// Root objects in a Ruby array and never unwind Ruby exceptions through Blood.
typedef struct {
    VALUE slots;
    int state;
    int64_t receiver;
    const char *method;
    const int64_t *args;
    size_t argc;
    long result;
} Context;

static VALUE invoke(VALUE opaque) {
    Context *c = (Context *)opaque;
    VALUE storage;
    VALUE *args = RB_ALLOCV_N(VALUE, storage, c->argc);
    for (size_t i=0; i<c->argc; ++i) {
        int64_t v = c->args[i];
        args[i] = v < 0 ? LONG2NUM(-1-v) : rb_ary_entry(c->slots, v);
    }
    VALUE obj = rb_funcallv(rb_ary_entry(c->slots,c->receiver),
                           rb_intern(c->method), (int)c->argc, args);
    RB_ALLOCV_END(storage);
    c->result = RARRAY_LEN(c->slots);
    rb_ary_push(c->slots, obj);
    return Qnil;
}

static int64_t rn_ast_call(uint64_t handle, int64_t receiver, const char *method,
                 const int64_t *args, size_t argc) {
    Context *c = (Context *)handle;
    if (c->state) return 0;
    c->receiver = receiver;
    c->method = method;
    c->args = args;
    c->argc = argc;
    rb_protect(invoke, (VALUE)c, &c->state);
    return c->state ? 0 : c->result;
}

static VALUE build(VALUE self, VALUE descriptor, VALUE sequence, VALUE initial) {
    Check_Type(initial, T_ARRAY);
    Context ctx = { .slots = rb_ary_dup(initial) };
    int fd = NUM2INT(descriptor);
    uint64_t seq = NUM2ULL(sequence);
    // The runner publishes the sequence number last. It cannot change
    // this worker's mapping until the inspect response has been sent.
    uint32_t header[4];
    if (pread(fd, header, sizeof header, 0) != sizeof header ||
        header[0] != (uint32_t)seq || header[1] != seq >> 32 ||
        header[2] != 0x41535402 || !header[3] || header[3] > (1u << 20)) return Qnil;
    size_t len = sizeof header + (size_t)header[3] * 4;
    struct stat st;
    if (fstat(fd, &st) || st.st_size < (off_t)len) return Qnil;
    const uint32_t *data = mmap(NULL, len, PROT_READ, MAP_SHARED, fd, 0);
    if (data == MAP_FAILED) return Qnil;
    int64_t index = rn_ast_build((uint64_t)&rn_ast_call, (uint64_t)&ctx, data + 4, header[3]);
    int trap = blood_last_trap_code();
    munmap((void *)data, len);
    if (ctx.state) rb_jump_tag(ctx.state);
    if (trap || !index) return Qnil;
    return rb_ary_entry(ctx.slots,index);
}

void Init_rubocop_blood_ast(void) {
    rb_define_singleton_method(rb_define_module("RuboCopBloodAST"), "build", build, 3);
}
