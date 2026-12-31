/* Test the actual installed callback. The optional lock observer is linked
 * separately and runs before there are any jobs. */
#include <stdio.h>
#include "uv.h"

extern void uv__work_done(uv_async_t *);

static uv_loop_t loops[2];

static int installed(uv_loop_t *loop) {
    return loop->wq_async.loop == loop &&
           loop->wq_async.async_cb == uv__work_done;
}

#ifdef WATCH_LOCK

/* In this diagnostic link alone, let two live loops disagree about
 * ownership. Only enter the internal callback, with both queues empty.
 * This deliberately violates libuv's invariant. Restore the field before
 * calling the public API again. */
/* This process never starts the worker pool. */
static int watching, count, chosen;
extern void __real_uv_mutex_lock(uv_mutex_t *);

void __wrap_uv_mutex_lock(uv_mutex_t *m) {
    if (watching) {
        count++;
        chosen = m == &loops[0].wq_mutex ? 0 : m == &loops[1].wq_mutex ? 1 : -1;
    }
    __real_uv_mutex_lock(m);
}

static int exercise(void) {
    for (int i = 0; i != 2; i++) {
        for (int j = 0; j != 2; j++) {
            uv_async_t *h = &loops[i].wq_async;
            h->loop = &loops[j];
            count = 0;
            watching = 1;
            h->async_cb(h);
            watching = 0;
            h->loop = &loops[i];
            if (count != 1 || chosen < 0) return 1;
            printf("%d", chosen);
        }
    }
    puts("");
    return 0;
}

#else

enum { jobs = 256 };
struct item {
    uv_work_t request;
    uv_loop_t *owner;
    unsigned int input, result, done;
};
static struct item pending[2][jobs];

static void work(uv_work_t *request) {
    struct item *item = request->data;
    item->result = 3 * item->input + 1;
}

static void after(uv_work_t *request, int status) {
    struct item *item = request->data;
    if (status || request != &item->request || request->loop != item->owner ||
        !installed(item->owner) || item->result != 3 * item->input + 1)
        item->done = 2;
    else
        item->done++;
}

static int exercise(void) {
    int total = 0;
    for (int j = 0; j != jobs; j++) {
        for (int i = 0; i != 2; i++) {
            struct item *item = &pending[i][j];
            item->owner = &loops[i];
            item->input = 2 * j + i;
            item->request.data = item;
            if (uv_queue_work(item->owner, &item->request, work, after))
                return 1;
        }
    }
    for (int i = 0; i != 2; i++) {
        if (uv_run(&loops[i], UV_RUN_DEFAULT)) return 2;
        for (int j = 0; j != jobs; j++) {
            if (pending[i][j].done != 1) return 3;
            total++;
        }
    }
    printf("%d\n", total);
    return 0;
}

#endif

int main(void) {
    for (int i = 0; i != 2; i++)
        if (uv_loop_init(&loops[i]) || !installed(&loops[i])) return 1;
    int status = exercise();
    if (status) return status + 1;
    for (int i = 0; i != 2; i++)
        if (!installed(&loops[i]) || uv_loop_close(&loops[i])) return 5;
    return fflush(stdout) == EOF;
}
