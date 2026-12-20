int k1_bytes(const uint8_t *bytes, size_t len, Cell *space, size_t capacity, K1Stats *stats) {
    if (!stats || !space || (len && !bytes) || capacity / 2 > UINT32_MAX) return 3;
    *stats = (K1Stats){0};
    Ref limit = (Ref)(capacity / 2);
    if (limit < 8 || len > (limit - 2) / 4) return 1;
    Heap heap = {space, space + limit, 1, limit, 0, stats};
    Heap *h = &heap;
    h->p[0] = h->spare[0] = (Cell){0};
    /* List layout checked by infer_c_abi. Each Cons needs four cells. */
    Ref xs = put(h, CON, 2, 0, 0);
    while (len) {
        Ref tail = put(h, LINK, 1, xs, 0);
        Ref fields = put(h, LINK, 0, num(h, bytes[--len]), tail);
        xs = put(h, CON, 3, fields, 0);
    }
    Ref cur = app(h, entry(h, 0), xs), stack = 0;
    while (!h->fault) {
        /* Leave room for one generated body. Larger steps can still
         * exhaust the space, in which case put sets a sticky fault. */
        if (h->next > limit - limit / 8) {
            collect(h, &cur, &stack);
            if (h->next > limit - limit / 8) return 1;
        }
        Cell *p = h->p;
        Cell c = p[cur];
        if (c.kind == NUM || c.kind == CON || c.kind == FUN) {
            if (!stack) {
                account(h);
                if (c.kind != NUM) return 3;
                stats->result = number(c);
                return 0;
            }
            cur = p[stack].x;
            stack = p[stack].y;
            continue;
        }
        if (c.kind == BODY) {
            Ref r = bodies[c.code](h, c.x);
            p[cur] = (Cell){LINK, 0, r, 0};
            continue;
        }
        if (c.kind == FAIL || !c.x) return 3;
        /* Suspend the redex until its operand reaches weak head form.
         * Updates in place let all uses share the result. */
        Ref demand = c.x;
        if ((c.kind == ADD || c.kind == SUB) && p[c.x].kind == NUM) demand = c.y;
        if (p[demand].kind > FUN) {
            stack = put(h, LINK, 0, cur, stack);
            cur = demand;
            continue;
        }
        Cell x = p[c.x];
        Ref r;
        switch (c.kind) {
        case LINK: /* indirection to a shared result */
            p[cur] = x;
            continue;
        case APP: {
            if (x.kind != FUN) return 3;
            Ref env = put(h, LINK, 0, c.y, x.x);
            if (x.y > 1) {
                p[cur] = (Cell){FUN, x.code, env, x.y - 1};
                continue;
            }
            r = bodies[x.code](h, env);
            break;
        }
        case FOLD: {
            /* Table layout is first tag, arm count, then body indices.
             * Supply all fields before their delayed induction hypotheses. */
            const unsigned *a = minors + c.code;
            if (x.kind != CON || x.code - a[0] >= a[1]) return 3;
            r = bodies[a[2 + x.code - a[0]]](h, c.y);
            for (Ref f = x.x; f; f = p[f].y)
                r = app(h, r, p[f].x);
            for (Ref f = x.x; f; f = p[f].y) {
                if (!p[f].code) continue;
                Ref ih = put(h, FOLD, c.code, p[f].x, c.y);
                r = app(h, r, ih);
            }
            break;
        }
        case ITER: {
            if (x.kind != NUM) return 3;
            Cell pair = p[c.y];
            r = pair.x;
            if (number(x)) {
                Ref pred = num(h, number(x) - 1);
                Ref step = app(h, pair.y, pred);
                Ref ih = put(h, ITER, 0, pred, c.y);
                r = app(h, step, ih);
            }
            break;
        }
        case INC: case DEC: case ADD: case SUB: {
            if (x.kind != NUM || (c.y && p[c.y].kind != NUM)) return 3;
            uint64_t m = number(x), n = c.y ? number(p[c.y]) : 1;
            if (c.kind == SUB || c.kind == DEC) r = num(h, m < n ? 0 : m - n);
            else {
                if (m > UINT64_MAX - n) return 2;
                r = num(h, m + n);
            }
            break;
        }
        default: return 3;
        }
        p[cur] = (Cell){LINK, 0, r, 0};
    }
    return h->fault;
}
