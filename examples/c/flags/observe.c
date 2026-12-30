/* Use public operations to construct every state. Observe the flags in
   the build headers without assigning to the private member. */
#include <stdio.h>
#include <uv.h>

static void never(uv_timer_t *timer) {
    (void) timer;
    puts("unexpected timeout");
}

int main(void) {
    uv_loop_t loop;
    uv_timer_t timer;
    uv_udp_t plain, requested;
    uv_pipe_t pipe;
    if (uv_loop_init(&loop)) return 1;
    if (uv_udp_init_ex(&loop, &plain, AF_UNSPEC)) return 2;
    if (uv_udp_init_ex(&loop, &requested, AF_UNSPEC | UV_UDP_RECVMMSG)) return 3;
    if (uv_timer_init(&loop, &timer)) return 4;
    if (uv_pipe_init(&loop, &pipe, 0)) return 5;

    printf("udp %08x %d %08x %d\n",
           plain.flags, uv_udp_using_recvmmsg(&plain),
           requested.flags, uv_udp_using_recvmmsg(&requested));
    uv_handle_t *handle = (uv_handle_t *) &timer;
    printf("initial %08x %d %d\n", timer.flags, uv_is_active(handle), uv_has_ref(handle));
    if (uv_timer_start(&timer, never, 60000, 0)) return 6;
    printf("started %08x %d %d\n", timer.flags, uv_is_active(handle), uv_has_ref(handle));
    uv_unref(handle);
    printf("unref %08x %d %d\n", timer.flags, uv_is_active(handle), uv_has_ref(handle));
    uv_ref(handle);
    if (uv_timer_stop(&timer)) return 7;
    printf("stopped %08x %d %d\n", timer.flags, uv_is_active(handle), uv_has_ref(handle));

    uv_stream_t *stream = (uv_stream_t *) &pipe;
    printf("pipe %08x %d %d\n", pipe.flags, uv_is_readable(stream), uv_is_writable(stream));
    uv_close(handle, NULL);
    uv_close((uv_handle_t *) &pipe, NULL);
    uv_close((uv_handle_t *) &plain, NULL);
    uv_close((uv_handle_t *) &requested, NULL);
    if (uv_run(&loop, UV_RUN_DEFAULT)) return 8;
    if (uv_loop_close(&loop)) return 9;
    return 0;
}
