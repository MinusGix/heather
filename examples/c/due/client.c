/* The comparison itself runs in the library. Keep generated records
 * separate from the real event loop and exercise both in one caller. */
#include <stdint.h>
#include <stdio.h>
#include <uv.h>

static void on_timer(uv_timer_t *timer) {
    (void)timer;
}

int main(void) {
    static const uint64_t edges[] = {
        0, 1, 2, 255, 256, 65535, 65536, UINT32_MAX,
        UINT64_C(1) << 32, INT64_MAX - 1, INT64_MAX, UINT64_C(1) << 63,
        (UINT64_C(1) << 63) + 1, UINT64_C(0xaa5500ffff0055aa), UINT64_MAX - 1, UINT64_MAX
    };
    static const uint64_t wait[] = {0, 23, UINT64_MAX};
    uv_loop_t loop, clock = {0};
    uv_timer_t live, record = {0};
    unsigned i;
    unsigned total = 65536 + 16 * 16 + 3;

    if (uv_loop_init(&loop) || uv_timer_init(&loop, &live)) return 1;
    record.loop = &clock;
    for (i = 0; i < total; ++i) {
        uv_timer_t *timer = &record;
        uint64_t x, y, result;
        if (i < 65536) {
            x = i / 256;
            y = i % 256;
        } else if (i < 65536 + 16 * 16) {
            x = edges[(i - 65536) / 16];
            y = edges[i % 16];
        } else {
            uint64_t request = wait[i - 65536 - 16 * 16];
            timer = &live;
            if (uv_timer_start(timer, on_timer, request, 0)) return 2;
            y = uv_now(&loop);
            x = request > UINT64_MAX - y ? UINT64_MAX : y + request;
        }
        if (timer == &record) {
            record.timeout = x;
            clock.time = y;
        }
        result = uv_timer_get_due_in(timer);
        if (result != (x > y ? x - y : 0)) return 3;
        if (timer->timeout != x || timer->loop != (timer == &record ? &clock : &loop) ||
            timer->loop->time != y) return 4;
    }
    if (uv_timer_stop(&live)) return 5;
    uv_close((uv_handle_t *)&live, NULL);
    if (uv_run(&loop, UV_RUN_DEFAULT) || uv_loop_close(&loop)) return 6;
    printf("%u synthetic pairs and 3 live timers\n", total - 3);
    return 0;
}
