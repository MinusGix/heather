/* Experimental K1. Caller supplies fresh slots, retained through result use.
 * On fault discard the result and reset the arena before reuse. */
#include <stdint.h>
#include <stddef.h>

typedef struct Slot Slot;
typedef struct Value Value;
typedef struct {
    Slot *slots;
    size_t remaining;
    enum { OK, NO_SPACE, OVERFLOW, BAD_VALUE, DEPTH_LIMIT } fault;
} Arena;
typedef Value (*Code)(Arena *, Slot *, unsigned);
enum Kind { UNIT, NAT, PAIR, DATA, CLOSURE, COREC };
struct Value {
    enum Kind kind;
    uint64_t number; /* Nat or constructor tag */
    Slot *items;     /* fields or captured locals */
    size_t length;
    Code code;
};
struct Slot { Value value; Slot *outer; int recursive; };

static inline Value k1_trap(void) { __builtin_trap(); }

/* Pass the remaining budget by value so siblings and loop iterations reuse it. */
static inline int enter(Arena *a, unsigned *depth) {
    if (!*depth) {
        a->fault = DEPTH_LIMIT;
        return 0;
    }
    --*depth;
    return 1;
}

static Slot *reserve(Arena *a, size_t n) {
    if (n > a->remaining) {
        a->fault = NO_SPACE;
        return NULL;
    }
    Slot *p = a->slots;
    a->slots += n;
    a->remaining -= n;
    return p;
}

static Value apply(Arena *a, Value f, Value x, unsigned depth) {
    if (a->fault) return (Value){0};
    if (f.kind != CLOSURE) {
        a->fault = BAD_VALUE;
        return (Value){0};
    }
    Slot *s = reserve(a, 1);
    if (!s) return (Value){0};
    *s = (Slot){x, f.items, 0};
    return f.code(a, s, depth);
}

static inline Value k1_proj(Arena *a, Value x, size_t field, unsigned depth) {
    if (x.kind != COREC || !x.length || field >= x.items[0].value.length) {
        a->fault = BAD_VALUE;
        return (Value){0};
    }
    Value thunk = x.items[0].value.items[field].value;
    Value step = apply(a, thunk, (Value){0}, depth);
    for (size_t i = 1; i < x.length && !a->fault; ++i)
        step = apply(a, step, x.items[i].value, depth);
    return step;
}

static inline Value k1_fold(Arena *a, Value x, size_t first, Code arms[], size_t n, Slot *env, unsigned depth, Code resume) {
    if (!enter(a, &depth)) return (Value){0};
    if (resume && x.kind == CLOSURE) {
        Slot *s = reserve(a, 1);
        if (!s) return (Value){0};
        *s = (Slot){x, env, 0};
        return (Value){.kind=CLOSURE, .items=s, .code=resume};
    }
    if (x.kind != DATA || x.number < first || x.number - first >= n) {
        a->fault = BAD_VALUE;
        return (Value){0};
    }
    Value f = arms[x.number - first](a, env, depth);
    for (size_t i = 0; i < x.length && !a->fault; ++i)
        f = apply(a, f, x.items[i].value, depth);
    for (size_t i = 0; i < x.length && !a->fault; ++i) {
        if (x.items[i].recursive) {
            Value ih = k1_fold(a, x.items[i].value, first, arms, n, env, depth, resume);
            f = apply(a, f, ih, depth);
        }
    }
    return f;
}

static inline Value k1_iter(Arena *a, Value acc, Value step, Value count, unsigned depth) {
    for (uint64_t i = 0; i < count.number && !a->fault; ++i) {
        Value f = apply(a, step, (Value){.kind=NAT, .number=i}, depth);
        acc = apply(a, f, acc, depth);
    }
    return acc;
}
