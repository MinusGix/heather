/* Linux only. A separate observation link records the real watcher
 * path and call arguments, with no workers or extra threads. */
#include <errno.h>
#include <poll.h>
#include <stddef.h>
#include <stdio.h>
#include <sys/eventfd.h>
#include <sys/resource.h>
#include "uv.h"
#include "unix/internal.h"

extern void uv__work_done(uv_async_t *);
extern int __real_uv_async_init(uv_loop_t *, uv_async_t *, uv_async_cb);
extern int __real_eventfd(unsigned int, int);
extern int __real_uv__io_init_start(uv_loop_t *, uv__io_t *, uv__io_cb_t, int, unsigned int);

_Static_assert(offsetof(uv_loop_t, async_io_watcher) == 456, "watcher");
_Static_assert(offsetof(uv_loop_t, async_io_watcher.fd) == 504, "descriptor");
_Static_assert(offsetof(uv_loop_t, async_wfd) == 512, "write descriptor");
_Static_assert(offsetof(uv_loop_t, handle_queue.prev) == 24, "tail");
_Static_assert(UV__ASYNC_IO == 2 && POLLIN == 1, "poll arguments");
_Static_assert((EFD_CLOEXEC | EFD_NONBLOCK) == 0x80800, "eventfd flags");

static uv_loop_t loop;
static uv_async_t extra;
static int stage, first, again, seen, io, descriptor, bad, exhaust;
static void *tail;

int __wrap_eventfd(unsigned int value, int flags) {
    if (!stage) return __real_eventfd(value, flags);
    if (stage != 1 || seen++ || value != 0 || flags != (EFD_CLOEXEC | EFD_NONBLOCK))
        bad = 1;
    /* Only this process, only during the system call. The kernel
     * returns EMFILE and the unmodified library handles the failure. */
    struct rlimit limit;
    if (exhaust) {
        if (getrlimit(RLIMIT_NOFILE, &limit) != 0) abort();
        struct rlimit none = {0, limit.rlim_max};
        if (setrlimit(RLIMIT_NOFILE, &none) != 0) abort();
    }
    descriptor = __real_eventfd(value, flags);
    int saved = errno;
    if (exhaust && setrlimit(RLIMIT_NOFILE, &limit) != 0) abort();
    if (exhaust ? descriptor != -1 || saved != EMFILE : descriptor < 0)
        bad = 1;
    errno = saved;
    return descriptor;
}

int __wrap_uv__io_init_start(uv_loop_t *l, uv__io_t *w, uv__io_cb_t kind, int fd, unsigned int events) {
    if (!stage) return __real_uv__io_init_start(l, w, kind, fd, events);
    if (stage != 1 || io++ || seen != 1 || l != &loop || w != &loop.async_io_watcher ||
        kind != UV__ASYNC_IO || fd != descriptor || events != POLLIN || loop.handle_queue.prev != tail)
        bad = 1;
    int status = __real_uv__io_init_start(l, w, kind, fd, events);
    if (status || loop.handle_queue.prev != tail || loop.async_io_watcher.fd != descriptor)
        bad = 1;
    return status;
}

int __wrap_uv_async_init(uv_loop_t *l, uv_async_t *h, uv_async_cb cb) {
    if (l != &loop || stage) abort();
    if (h == &loop.wq_async) {
        if (first++ || again || cb != uv__work_done || l->async_io_watcher.fd != -1) bad = 1;
        stage = 1;
    } else {
        if (again++ || first != 1 || h != &extra || l->async_io_watcher.fd != descriptor) bad = 1;
        stage = 2;
    }
    tail = l->handle_queue.prev;
    int status = __real_uv_async_init(l, h, cb);
    if (exhaust) {
        if (status != UV_EMFILE || h->loop || h->async_cb || l->handle_queue.prev != tail) bad = 1;
    } else {
        if (status || h->loop != l || h->async_cb != cb || h->handle_queue.prev != tail ||
            l->handle_queue.prev != &h->handle_queue || l->async_wfd != -1) bad = 1;
    }
    stage = 0;
    return status;
}

int main(int argc, char **argv) {
    (void) argv;
    exhaust = argc > 1;
    int status = uv_loop_init(&loop);
    if (bad || first != 1 || seen != 1) return 1;
    if (exhaust) {
        if (io || again || status != UV_EMFILE) return 2;
        puts("closed eventfd EMFILE");
    } else {
        if (status || io != 1) return 3;
        if (uv_async_init(&loop, &extra, NULL) || bad || again != 1 || seen != 1 || io != 1) return 4;
        uv_close((uv_handle_t *) &extra, NULL);
        if (uv_run(&loop, UV_RUN_DEFAULT) || uv_loop_close(&loop)) return 5;
        puts("closed eventfd io open");
    }
    return fflush(stdout) == EOF;
}
