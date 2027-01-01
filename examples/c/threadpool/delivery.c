/* Run both cases on a single worker. Check publication on the worker
 * thread and read the application fields after the loop has returned. */
#include <stddef.h>
#include <stdio.h>
#include <stdlib.h>
#include <uv.h>

_Static_assert(offsetof(uv_work_t, data) == 0, "request data slot");
_Static_assert(sizeof(((uv_work_t*) 0)->data) == 8, "pointer bytes");
_Static_assert(sizeof(((uv_loop_t*) 0)->active_reqs.count) == 4, "count bytes");

static uv_loop_t loop;
static uv_work_t request;
static int token;
static unsigned visits;

static void work(uv_work_t* req) {
    if (req != &request || req->loop != &loop || req->data != &token)
        abort();
    ++visits;
}

void delivered(uv_work_t* req, int status) {
    req->data = 0;
}

int main(void) {
    if (uv_loop_init(&loop) != 0)
        return 1;

    for (unsigned i = 0; i < 128; ++i) {
        int call = i & 1;
        request.data = &token;
        if (loop.active_reqs.count != 0)
            return 2;
        if (uv_queue_work(&loop, &request, work, call ? delivered : NULL) != 0)
            return 3;
        if (loop.active_reqs.count != 1)
            return 4;
        if (uv_run(&loop, UV_RUN_DEFAULT) != 0)
            return 5;
        if (visits != i + 1)
            return 6;
        printf("%u %d %u %s\n", visits, call, loop.active_reqs.count,
               request.data == &token ? "token" : request.data == NULL ? "null" : "other");
    }
    return uv_loop_close(&loop) != 0;
}
