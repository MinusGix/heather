/* Exercise the library's actual allocator dispatch. Use one allocation at
   a time and change errno even in the free callback. Never read the old
   pointer after a successful realloc or a call that frees the allocation. */
#include "uv-common.h"
#include <errno.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>

static unsigned live;
static int fail;
static char trace[16];
static size_t used;

static void record(char c) {
    if (used + 1 >= sizeof trace) abort();
    trace[used++] = c;
    trace[used] = '\0';
}

static void reset(void) {
    used = 0;
    trace[0] = '\0';
}

static void *allocate(size_t n) {
    record('M');
    if (!n || live) abort();
    if (fail) {
        errno = ENOMEM;
        return NULL;
    }
    void *p = malloc(n);
    if (!p) abort();
    live = 1;
    return p;
}

static void *resize(void *p, size_t n) {
    record('R');
    if (!n || live != (p != NULL)) abort();
    if (fail) {
        errno = ENOMEM;
        return NULL;
    }
    void *q = realloc(p, n);
    if (!q) abort();
    live = 1;
    errno = ERANGE;
    return q;
}

static void release(void *p) {
    record('F');
    if (live != (p != NULL)) abort();
    free(p);
    live = 0;
    errno = EDOM;
}

static void check(int ok) {
    if (!ok) {
        fprintf(stderr, "unexpected allocator behavior (trace %s, live %u)\n", trace, live);
        exit(1);
    }
}

static void prefix(const unsigned char *p, size_t n) {
    for (size_t i = 0; i < n; ++i)
        check(p[i] == (unsigned char)(0x60 + i));
}

static void trial(int dispose, int present, size_t n, int failure) {
    fail = 0;
    reset();
    unsigned char *old = present ? uv__malloc(8) : NULL;
    if (present) {
        check(live == 1 && !strcmp(trace, "M"));
        for (size_t i = 0; i < 8; ++i) old[i] = (unsigned char)(0x60 + i);
    }
    reset();
    fail = failure;
    errno = EINVAL;
    unsigned char *q = dispose ? uv__reallocf(old, n) : uv__realloc(old, n);
    int e = errno;
    if (!n) {
        check(!q && !live && !strcmp(trace, "F") && e == EINVAL);
    } else if (failure) {
        check(!q && live == (unsigned)(present && !dispose) && e == ENOMEM);
        check(!strcmp(trace, dispose ? "RF" : "R"));
        if (present && !dispose) prefix(old, 8);
    } else {
        check(q && live == 1 && !strcmp(trace, "R") && e == ERANGE);
        if (present) prefix(q, n < 8 ? n : 8);
        memset(q, 1, n);
    }
    printf("%s %s %u %s %s live=%u\n", dispose ? "reallocf" : "realloc",
           present ? "old" : "null", (unsigned)n,
           !n ? "zero" : failure ? "failure" : "success", trace, live);
    if (live) {
        reset();
        errno = EINVAL;
        if (q) uv__free(q);
        else uv__free(old);  /* Only reachable on a retained allocation. */
        check(errno == EINVAL && !live && !strcmp(trace, "F"));
    }
}

int main(void) {
    check(!uv_replace_allocator(allocate, resize, calloc, release));
    /* Try every remaining mask before the first allocation. The rejected
       calls must leave the test allocator available for the trials below. */
    for (unsigned mask = 1; mask < 16; ++mask) {
        check(uv_replace_allocator(mask & 1 ? NULL : malloc,
                                   mask & 2 ? NULL : realloc,
                                   mask & 4 ? NULL : calloc,
                                   mask & 8 ? NULL : free) == UV_EINVAL);
    }
    check(uv_version() == UV_VERSION_HEX);
    check(!uv__malloc(0) && !used);
    fail = 1;
    errno = 0;
    void *p = uv__malloc(8);
    check(!p && errno == ENOMEM && !live && !strcmp(trace, "M"));
    for (int dispose = 0; dispose <= 1; ++dispose) {
        for (int present = 0; present <= 1; ++present) {
            trial(dispose, present, 0, 0);
            trial(dispose, present, 16, 1);
            trial(dispose, present, 3, 0);
            trial(dispose, present, 8, 0);
            trial(dispose, present, 16, 0);
        }
    }
    return 0;
}
