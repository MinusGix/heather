#include <uv.h>

uint64_t handle_time(const uv_handle_t *handle) {
    return uv_now(uv_handle_get_loop(handle));
}
