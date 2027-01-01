/* Exercise the real completion callbacks. One worker, two loops. The
 * control loop holds the worker before and after each batch so no
 * timing assumptions or sleeps determine the cancellation outcome. */
#include <stdio.h>
#include <stdlib.h>
#include "uv-common.h"

#define CHECK(test) do { if (!(test)) failed(#test, __LINE__); } while (0)

enum { count = 6 };
static uv_loop_t client, control;
static uv_sem_t waiting, release;
static int measuring, no_wait, wrap;
static int order[count + 1], emitted, normal, cancelled, batches;

struct job {
    int id, cancel, ran;
    uv_work_t req;
};
_Static_assert(offsetof(struct job, req) > 0, "request is a subobject");
static struct job *jobs[count + 1];
static void (*completion)(struct uv__work *, int);

static void failed(const char *test, int line) {
    fprintf(stderr, "line %d failed %s\n", line, test);
    fflush(stderr);
    _Exit(1);
}

static void hold(uv_work_t *r) {
    CHECK(r->loop == &control);
    uv_sem_post(&waiting);
    uv_sem_wait(&release);
}

static void work(uv_work_t *r) {
    struct job *j = r->data;
    j->ran++;
}

static void forbidden(uv_work_t *r) {
    (void) r;
    failed("cancelled null-callback request ran", __LINE__);
}

static void submit(int id, int cancel);

/* Test the shared sentinel while the original batch is being drained.
 * A new item queued by the first callback must stay in that sentinel
 * until all remaining callbacks in the original batch have returned. */
static void shared(int pending) {
    CHECK(uv_mutex_trylock(&client.wq_mutex) == 0);
    struct uv__queue *h = &client.wq;
    struct uv__queue *expected = pending ? &jobs[count]->req.work_req.wq : h;
    CHECK(h->next == expected && h->prev == expected);
    CHECK(expected->next == h && expected->prev == h);
    uv_mutex_unlock(&client.wq_mutex);
}

/* The last handler deliberately changes the metrics that the callback
 * must use. A stale copy from before dispatch gives a different result
 * for both timeout branches. The blocked worker cannot touch this loop. */
static void set_metrics(uint64_t events, uint64_t pending, int timeout) {
    uv_loop_t *loop = &client;
    uv_metrics_t *m = &uv__get_loop_metrics(loop)->metrics;
    m->events = events;
    m->events_waiting = pending;
    uv__get_internal_fields(loop)->current_timeout = timeout;
}

static void done(uv_work_t *r, int status) {
    struct job *j = r->data;
    CHECK(r->loop == &client && r == &j->req);
    CHECK(emitted <= count && j->id == order[emitted]);
    CHECK(r->after_work_cb == done && r->work_req.done == completion);
    /* This job has already been unregistered. The first handler
     * adds one new request, which the second batch must retire. */
    CHECK(client.active_reqs.count == (unsigned)(count - emitted - !emitted));
    CHECK(j == jobs[j->id] && j->ran == !j->cancel);
    CHECK(status == (j->cancel ? UV_ECANCELED : 0));
    CHECK((r->work_req.work != NULL) == j->cancel);
    if (j->cancel)
        cancelled++;
    else
        normal++;
    shared(emitted > 0 && emitted < count);
    if (emitted == 0) {
        submit(count, 1);
        CHECK(client.active_reqs.count == count);
        CHECK(uv_cancel((uv_req_t *) &jobs[count]->req) == 0);
        shared(1);
    }
    if (measuring && emitted == count - 1)
        set_metrics(wrap ? UINT64_MAX - 2 : 41, wrap ? UINT64_MAX - 1 : 9, no_wait ? 0 : -1);
    emitted++;
    jobs[j->id] = NULL;
    free(j);
}

static void submit(int id, int cancel) {
    CHECK(!jobs[id]);
    struct job *j = jobs[id] = calloc(1, sizeof(*j));
    CHECK(j);
    j->id = id;
    j->cancel = cancel;
    j->req.data = j;
    CHECK(uv_queue_work(&client, &j->req, work, done) == 0);
    CHECK(j->req.type == UV_WORK && j->req.loop == &client);
    CHECK(j->req.work_cb == work && j->req.after_work_cb == done);
    CHECK(j->req.work_req.loop == &client && j->req.work_req.done == completion);
}

/* Invoke the installed callback directly to isolate its own adjustment
 * from the poller's separate event count. Read the result through the
 * public API on return, including the singleton and empty fast paths. */
static void measure(unsigned mask) {
    uv_async_cb volatile cb = client.wq_async.async_cb;
    uv_metrics_t many, one, empty;
    CHECK(cb == uv__work_done);
    set_metrics(12, 33, no_wait ? -1 : 0);
    cb(&client.wq_async);
    CHECK(emitted == count);
    CHECK(client.active_reqs.count == 1);
    shared(1);
    CHECK(uv_metrics_info(&client, &many) == 0);
    cb(&client.wq_async);
    CHECK(emitted == count + 1);
    CHECK(client.active_reqs.count == 0);
    shared(0);
    CHECK(uv_metrics_info(&client, &one) == 0);
    set_metrics(0, 0, 0);
    cb(&client.wq_async);
    CHECK(emitted == count + 1);
    CHECK(uv_metrics_info(&client, &empty) == 0);
    printf("%u %d %d %llu %llu %llu %llu %llu %llu\n", mask, wrap, no_wait,
           (unsigned long long) many.events, (unsigned long long) many.events_waiting,
           (unsigned long long) one.events, (unsigned long long) one.events_waiting,
           (unsigned long long) empty.events, (unsigned long long) empty.events_waiting);
}

static void batch(unsigned mask) {
    uv_work_t before, after, skipped, invalid = {0};
    int next = 0;
    emitted = 0;
    CHECK(uv_queue_work(&control, &before, hold, NULL) == 0);
    uv_sem_wait(&waiting);
    completion = before.work_req.done;
    CHECK(completion && before.after_work_cb == NULL);
    CHECK(uv_queue_work(&client, &invalid, NULL, done) == UV_EINVAL);
    CHECK(client.active_reqs.count == 0 && !invalid.loop && !invalid.after_work_cb);
    CHECK(uv_queue_work(&control, &skipped, forbidden, NULL) == 0);
    CHECK(uv_cancel((uv_req_t *) &skipped) == 0);
    CHECK(skipped.work_req.done == completion && !skipped.after_work_cb);
    for (int i = 0; i < count; i++)
        submit(i, (mask >> i) & 1);
    for (int i = count - 1; i >= 0; i--) {
        if (jobs[i]->cancel) {
            CHECK(uv_cancel((uv_req_t *) &jobs[i]->req) == 0);
            order[next++] = i;
        }
    }
    for (int i = 0; i < count; i++)
        if (!jobs[i]->cancel)
            order[next++] = i;
    order[next] = count;
    CHECK(uv_queue_work(&control, &after, hold, NULL) == 0);
    uv_sem_post(&release);
    uv_sem_wait(&waiting);
    CHECK(client.active_reqs.count == count && control.active_reqs.count == 3);
    CHECK(after.work_req.done == completion && !after.after_work_cb);

    /* Compare all links to known live addresses before letting the
     * event loop run. Cancellation order differs from submission order. */
    uv_mutex_lock(&client.wq_mutex);
    struct uv__queue *h = &client.wq;
    struct uv__queue *last = h;
    for (int i = 0; i < count; i++) {
        struct uv__queue *q = &jobs[order[i]]->req.work_req.wq;
        CHECK(last->next == q && q->prev == last);
        last = q;
    }
    CHECK(last->next == h && h->prev == last);
    uv_mutex_unlock(&client.wq_mutex);

    if (measuring)
        measure(mask);
    else
        CHECK(uv_run(&client, UV_RUN_DEFAULT) == 0);
    CHECK(emitted == count + 1);
    CHECK(client.active_reqs.count == 0);
    for (int i = 0; i <= count; i++)
        CHECK(!jobs[i]);
    shared(0);
    uv_sem_post(&release);
    CHECK(uv_run(&control, UV_RUN_DEFAULT) == 0);
    CHECK(control.active_reqs.count == 0);
    batches++;
}

int main(int argc, char **argv) {
    CHECK(argc == 1 || (argc == 2 && strcmp(argv[1], "--metrics") == 0));
    measuring = argc == 2;
    CHECK(uv_loop_init(&client) == 0 && uv_loop_init(&control) == 0);
    CHECK(uv_sem_init(&waiting, 0) == 0 && uv_sem_init(&release, 0) == 0);
    for (wrap = 0; wrap <= measuring; wrap++)
        for (no_wait = 0; no_wait <= measuring; no_wait++)
            for (unsigned mask = 0; mask < (1u << count); mask++)
                batch(mask);
    uv_sem_destroy(&release);
    uv_sem_destroy(&waiting);
    CHECK(uv_loop_close(&control) == 0 && uv_loop_close(&client) == 0);
    printf("batches %d normal %d cancelled %d status %d\n",
           batches, normal, cancelled, UV_ECANCELED);
    return 0;
}
