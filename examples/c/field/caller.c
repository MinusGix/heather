/* Only initialize the selected members. These are concrete tests of
   individual getters. The objects are never passed to the event loop. */
#include <stdint.h>
#include <stdio.h>
#include <uv.h>

#ifdef CHECK_CALLER
uint64_t handle_time(const uv_handle_t *);
#endif

static uint64_t sample(unsigned i) {
    switch (i) {
    case 0: return 0;
    case 1: return UINT64_MAX;
    case 2: return INT64_MAX;
    case 3: return UINT64_C(1) << 63;
    default: return (uint64_t)(i - 3) * UINT64_C(11400714819323198485);
    }
}

static int64_t signed_sample(uint64_t v) {
    return v <= INT64_MAX ? (int64_t)v : -1 - (int64_t)(UINT64_MAX - v);
}

int main(void) {
    uv_handle_t handle;
    uv_loop_t loops[2];
    uv_req_t request;
    uv_stream_t stream;
    uv_udp_t udp;
    uv_process_t process;
    uv_fs_t fs;
    uv_timer_t timer;
    const char path[] = "file";
    unsigned i;
    _Static_assert(sizeof(ssize_t) == 8 && sizeof(int) == 4, "profile");

    for (i = 0; i < 65540; i++) {
        uint64_t a = sample(i);
        uint64_t b = ~a;
        uv_loop_t *loop = &loops[i % 2];
        loops[0].time = a;
        loops[1].time = b;
        handle.loop = loop;
        handle.type = i % 2 ? UV_TIMER : UV_TCP;
        request.type = i % 2 ? UV_WRITE : UV_CONNECT;
        stream.write_queue_size = a;
        udp.send_queue_size = b;
        udp.send_queue_count = a;
        process.pid = i % 2 ? INT32_MAX : INT32_MIN;
        fs.fs_type = i % 2 ? UV_FS_UNKNOWN : UV_FS_STAT;
        fs.result = signed_sample(a);
        fs.ptr = i % 2 ? (void *)&fs : NULL;
        fs.path = i % 2 ? path : NULL;
        timer.repeat = b;
        if (uv_handle_get_type(&handle) != handle.type ||
            uv_handle_get_loop(&handle) != loop ||
            uv_req_get_type(&request) != request.type) return 1;
        if (uv_stream_get_write_queue_size(&stream) != a ||
            uv_udp_get_send_queue_size(&udp) != b ||
            uv_udp_get_send_queue_count(&udp) != a ||
            uv_process_get_pid(&process) != process.pid) return 2;
        if (uv_fs_get_type(&fs) != fs.fs_type ||
            uv_fs_get_result(&fs) != signed_sample(a) ||
            uv_fs_get_ptr(&fs) != fs.ptr || uv_fs_get_path(&fs) != fs.path ||
            uv_fs_get_statbuf(&fs) != &fs.statbuf) return 3;
        if (uv_now(uv_handle_get_loop(&handle)) != (i % 2 ? b : a) ||
            uv_timer_get_repeat(&timer) != b) return 4;
#ifdef CHECK_CALLER
        if (handle_time(&handle) != (i % 2 ? b : a)) return 6;
#endif
#ifdef _WIN32
        if (uv_backend_fd(loop) != -1) return 5;
#else
        loop->backend_fd = process.pid;
        if (uv_backend_fd(loop) != process.pid) return 5;
#endif
    }
    printf("%u member and handle-to-loop tests passed\n", i);
    return 0;
}
