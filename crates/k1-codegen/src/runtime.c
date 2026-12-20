/* Appended to runtime.h in each generated translation unit. */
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
    if (!a->slots || n > a->remaining) {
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
    if (f.kind != CLOSURE || !f.code) {
        a->fault = BAD_VALUE;
        return (Value){0};
    }
    Slot *s = reserve(a, 1);
    if (!s) return (Value){0};
    *s = (Slot){x, f.items, 0};
    return f.code(a, s, depth);
}

static inline Value k1_force(Arena *a, Value f, unsigned depth) {
    if (f.kind != THUNK || !f.code) {
        a->fault = BAD_VALUE;
        return (Value){0};
    }
    return f.code(a, f.items, depth);
}

static inline Value k1_field(Arena *a, Value x, size_t field) {
    if ((x.kind != PAIR && x.kind != COREC) || !x.items || field >= x.length) {
        a->fault = BAD_VALUE;
        return (Value){0};
    }
    return x.items[field].value;
}

static inline Value k1_proj(Arena *a, Value x, size_t field, unsigned depth) {
    if (x.kind != COREC || !x.length || !x.items) {
        a->fault = BAD_VALUE;
        return (Value){0};
    }
    Value thunk = k1_field(a, x.items[0].value, field);
    Value step = k1_force(a, thunk, depth);
    for (size_t i = 1; i < x.length && !a->fault; ++i)
        step = apply(a, step, x.items[i].value, depth);
    return step;
}

static inline Value k1_fold(Arena *a, Value x, size_t first, Code arms[], size_t n, Slot *env, unsigned depth, Code resume) {
    if (!enter(a, &depth)) return (Value){0};
    /* Save the partially applied arm for a recursive final field.
     * Unwind inside out so every strict IH is evaluated in source order. */
    Slot *pending = NULL;
    Value f;
    for (;;) {
        if (resume && (x.kind == CLOSURE || x.kind == THUNK)) {
            /* A force passes captured slots directly. Supply the empty argument
             * frame that a live application would otherwise create for resume. */
            Slot *s = reserve(a, x.kind == THUNK ? 2 : 1);
            if (!s) return (Value){0};
            *s = (Slot){x, env, 0};
            if (x.kind == THUNK) s[1] = (Slot){.outer=s};
            f = (Value){.kind=x.kind, .items=s + (x.kind == THUNK), .code=resume};
            break;
        }
        if (x.kind != DATA || (x.length && !x.items) || x.number < first || x.number - first >= n) {
            a->fault = BAD_VALUE;
            return (Value){0};
        }
        f = arms[x.number - first](a, env, depth);
        for (size_t i = 0; i < x.length && !a->fault; ++i)
            f = apply(a, f, x.items[i].value, depth);
        for (size_t i = 0; i + 1 < x.length && !a->fault; ++i) {
            if (x.items[i].recursive) {
                Value ih = k1_fold(a, x.items[i].value, first, arms, n, env, depth, resume);
                f = apply(a, f, ih, depth);
            }
        }
        if (a->fault || !x.length || !x.items[x.length - 1].recursive) break;
        Slot *s = reserve(a, 1);
        if (!s) return (Value){0};
        *s = (Slot){f, pending, 0};
        pending = s;
        x = x.items[x.length - 1].value;
    }
    while (pending && !a->fault) {
        f = apply(a, pending->value, f, depth);
        pending = pending->outer;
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
