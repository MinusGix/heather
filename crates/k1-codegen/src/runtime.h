/* Experimental K1. Caller supplies fresh slots, retained through result use.
 * On fault discard the result and reset the arena before reuse. */
#include <stdint.h>
#include <stddef.h>

typedef struct Slot Slot;
typedef struct Value Value;
typedef struct {
    Slot *slots;
    size_t remaining;
    enum { OK, NO_SPACE, OVERFLOW, BAD_VALUE } fault;
} Arena;
typedef Value (*Code)(Arena *, Slot *);
enum Kind { UNIT, NAT, PAIR, DATA, CLOSURE, COREC };
struct Value {
    enum Kind kind;
    uint64_t number; /* Nat or constructor tag */
    Slot *items;     /* fields or captured locals */
    size_t length;
    Code code;
};
struct Slot { Value value; Slot *outer; int recursive; };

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

static Value apply(Arena *a, Value f, Value x) {
    if (a->fault) return (Value){0};
    if (f.kind != CLOSURE) {
        a->fault = BAD_VALUE;
        return (Value){0};
    }
    Slot *s = reserve(a, 1);
    if (!s) return (Value){0};
    *s = (Slot){x, f.items, 0};
    return f.code(a, s);
}

static inline Value k1_proj(Arena *a, Value x, size_t field) {
    if (x.kind != COREC || !x.length || field >= x.items[0].value.length) {
        a->fault = BAD_VALUE;
        return (Value){0};
    }
    Value thunk = x.items[0].value.items[field].value;
    Value step = apply(a, thunk, (Value){0});
    for (size_t i = 1; i < x.length && !a->fault; ++i)
        step = apply(a, step, x.items[i].value);
    return step;
}

static inline Value k1_fold(Arena *a, Value x, size_t first, Value arms[], size_t n) {
    if (x.kind != DATA || x.number < first || x.number - first >= n) {
        a->fault = BAD_VALUE;
        return (Value){0};
    }
    Value f = arms[x.number - first];
    for (size_t i = 0; i < x.length && !a->fault; ++i)
        f = apply(a, f, x.items[i].value);
    for (size_t i = 0; i < x.length && !a->fault; ++i) {
        if (x.items[i].recursive) {
            Value ih = k1_fold(a, x.items[i].value, first, arms, n);
            f = apply(a, f, ih);
        }
    }
    return f;
}

static inline Value k1_iter(Arena *a, Value acc, Value step, Value count) {
    for (uint64_t i = 0; i < count.number && !a->fault; ++i) {
        Value f = apply(a, step, (Value){.kind=NAT, .number=i});
        acc = apply(a, f, acc);
    }
    return acc;
}
