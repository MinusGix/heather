/* A caller of the linked timer pair. Keep the wrapper in a separate
 * translation unit so the three compilers can vary independently. */
#include <stdint.h>
#include <stdio.h>
#include <uv.h>

extern uint64_t set_and_get(uv_timer_t *, uint64_t);

int main(void) {
    static const uint64_t boundaries[] = {
        65536, UINT32_MAX, UINT64_C(1) << 32, INT64_MAX, UINT64_C(1) << 63,
        UINT64_C(0xaa5500ffff0055aa), UINT64_MAX
    };
    uv_loop_t loop;
    uv_timer_t timer;
    unsigned i;
    unsigned total = 65536 + sizeof boundaries / sizeof boundaries[0];

    if (uv_loop_init(&loop) || uv_timer_init(&loop, &timer)) return 1;
    timer.data = &i;
    for (i = 0; i < total; ++i) {
        uint64_t value = i < 65536 ? i : boundaries[i - 65536];
        if (set_and_get(&timer, value) != value || timer.data != &i) return 2;
    }
    if (loop.stop_flag != 0) return 3;
    uv_stop(&loop);
    if (loop.stop_flag != 1) return 4;
    if (uv_run(&loop, UV_RUN_NOWAIT) || loop.stop_flag != 0) return 5;
    uv_close((uv_handle_t *)&timer, NULL);
    if (uv_run(&loop, UV_RUN_DEFAULT) || uv_loop_close(&loop)) return 6;
    printf("%u timer round trips, stop flag 0 1 0\n", total);
    return 0;
}
