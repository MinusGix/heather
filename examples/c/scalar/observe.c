/* Exercise the actual library with live file descriptors. */
#include <limits.h>
#include <stdio.h>
#include <unistd.h>
#include <uv.h>

/* libuv's private query is present in both static archives. */
extern int uv__getiovmax(void);

int main(void) {
    if (uv__getiovmax() != 1024 || uv_cpumask_size() != 1024)
        return 1;
    int fds[2];
    if (pipe(fds))
        return 2;
    for (int i = 0; i < 2; i++) {
        uv_os_fd_t handle = uv_get_osfhandle(fds[i]);
        int recovered = uv_open_osfhandle(handle);
        if (handle != fds[i] || recovered != fds[i])
            return 3;
    }
    char sent = 'q', received = 0;
    if (write(fds[1], &sent, 1) != 1 || read(fds[0], &received, 1) != 1 ||
        received != sent || close(fds[1]) || close(fds[0]))
        return 4;
    const int edges[] = {INT_MIN, INT_MIN + 1, -4095, -1, 0, 1, 4095, INT_MAX};
    unsigned n = 0;
    for (; n < 65544; n++) {
        int x = n < 8 ? edges[n] : (int)(n - 8) - 32768;
        int expected = x > 0 ? -x : x;
        if (uv_translate_sys_error(x) != expected)
            return 5;
    }
    printf("%u translations and 6 size and descriptor calls\n", n);
    return 0;
}
