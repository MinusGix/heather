#include <uv.h>

uint64_t set_and_get(uv_timer_t *timer, uint64_t value) {
    uv_timer_set_repeat(timer, value);
    return uv_timer_get_repeat(timer);
}
