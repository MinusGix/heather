/* C11 control for an independent interpreter. Reproduce the two
 * field placements without libuv's headers, aliases or workers.
 * Use an interpreter for cases with undefined behavior. */
#include <stddef.h>

struct loop;

struct notification {
    void *data;
    struct loop *loop;
#if WINDOWS_OFFSETS
    unsigned char rest[208];
#else
    unsigned char rest[112];
#endif
};

struct lock {
    unsigned long long marker;
    unsigned char rest[32];
};

struct loop {
#if WINDOWS_OFFSETS
    unsigned char before[208];
#else
    unsigned char before[136];
#endif
    struct lock wq_mutex;
    struct notification wq_async;
#if !WINDOWS_OFFSETS
    unsigned char after[544];
#endif
};

static struct loop *owner(struct notification *handle) {
#if STORED
    return handle->loop;
#else
    return (struct loop *) ((char *) handle - offsetof(struct loop, wq_async));
#endif
}

int main(void) {
    struct loop a, b;
    struct notification *handle = &a.wq_async;
    a.wq_mutex.marker = 11;
    b.wq_mutex.marker = 22;
#if CASE == 0
    handle->loop = &a;
#elif CASE == 1
    handle->loop = &b;
#elif CASE == 2
    /* back pointer left uninitialized */
#elif CASE == 3
    struct notification detached;
    handle = &detached;
    handle->loop = &a;
#elif CASE == 4
    {
        struct loop old;
        old.wq_mutex.marker = 33;
        handle->loop = &old;
    }
#else
#error Unexpected case
#endif
    return (int) owner(handle)->wq_mutex.marker;
}
