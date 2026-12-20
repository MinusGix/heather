/* Graph reduction. Each generated function builds one lambda body or
 * selected minor. Only the reducer forces nodes, never the C call stack.
 * References are one-based indices within the active semispace. */
typedef uint32_t Ref;
typedef K1Cell Cell;
typedef struct {
    Cell *p, *spare;
    Ref next, limit;
    int fault;
    K1Stats *stats;
} Heap;
typedef Ref (*Body)(Heap *, Ref);
/* NUM stores a split uint64_t. FUN stores the body index in code,
 * environment in x and remaining arity in y. All other x/y are references.
 * LINK pairs represent bindings, fields (code marks recursion), stack
 * frames and indirections. Only indirections are entered by the reducer. */
enum { MOVED, NUM, CON, FUN, LINK, APP, FOLD, ITER, INC, DEC, ADD, SUB, BODY, FAIL };

static inline Ref put(Heap *h, unsigned kind, unsigned code, Ref x, Ref y) {
    if (h->next == h->limit) {
        h->fault = 1;
        return 0;
    }
    Ref i = h->next++;
    h->p[i] = (Cell){kind, code, x, y};
    return i;
}
static inline Ref num(Heap *h, uint64_t n) {
    return put(h, NUM, 0, (Ref)n, (Ref)(n >> 32));
}
static uint64_t number(Cell c) { return ((uint64_t)c.y << 32) | c.x; }
static inline Ref local(Heap *h, Ref env, unsigned k) {
    while (k--) env = h->p[env].y;
    return h->p[env].x;
}

/* Cheney copying at reduction boundaries. The suspended demands and
 * current redex are the only roots. No raw cell pointers survive a flip. */
static Ref copy(Heap *h, Ref i) {
    if (!i) return 0;
    Cell *c = h->spare + i;
    if (c->kind != MOVED) {
        h->p[h->next] = *c;
        *c = (Cell){MOVED, h->next++, 0, 0};
    }
    return c->code;
}
static void account(Heap *h) {
    size_t used = h->next - 1;
    if (h->stats->peak < used) h->stats->peak = used;
    h->stats->allocated += used;
}
static void collect(Heap *h, Ref *cur, Ref *stack) {
    account(h);
    Cell *old = h->p;
    h->p = h->spare;
    h->spare = old;
    h->next = 1;
    *cur = copy(h, *cur);
    *stack = copy(h, *stack);
    for (Ref i = 1; i < h->next; ++i) {
        Cell *c = h->p + i;
        if (c->kind == NUM) continue;
        c->x = copy(h, c->x);
        if (c->kind != FUN) c->y = copy(h, c->y);
    }
    size_t live = h->next - 1;
    h->stats->allocated -= live;
    if (h->stats->live < live) h->stats->live = live;
    ++h->stats->collections;
}

/* Fuse applications of known lambdas while building the graph. Delay
 * saturated bodies until demanded, including recursive calls in minors. */
static Ref app(Heap *h, Ref fun, Ref arg) {
    Cell f = h->p[fun];
    if (f.kind != FUN) return put(h, APP, 0, fun, arg);
    Ref env = put(h, LINK, 0, arg, f.x);
    return put(h, f.y == 1 ? BODY : FUN, f.code, env, f.y - 1);
}
