/* Drive the public caller. Each response includes the bytes on both
 * sides of the buffer. The client also checks the returned pointer. */
#include <stdint.h>
#include <stdio.h>
#include <string.h>
#ifdef _WIN32
#include <fcntl.h>
#include <io.h>
#endif
#include "uv.h"

_Static_assert(sizeof(int) == 4 && sizeof(size_t) == 8, "x64");

static int known(int err) {
    switch (err) {
#define KNOWN(name, msg) case UV_##name:
        UV_ERRNO_MAP(KNOWN)
#undef KNOWN
            return 1;
        default:
            return 0;
    }
}

int main(void) {
    unsigned char row[13];
#ifdef _WIN32
    if (_setmode(_fileno(stdin), _O_BINARY) < 0 ||
        _setmode(_fileno(stdout), _O_BINARY) < 0) return 1;
#endif
    while (fread(row, 1, sizeof row, stdin) == sizeof row) {
        char bytes[40];
        int err;
        size_t n;
        memcpy(&err, row, 4);
        memcpy(&n, row + 4, 8);
        if (row[12] > 1 || (row[12] && (n || !known(err)))) return 2;
        if (n > 32 && !(n == SIZE_MAX && known(err))) return 3;
        memset(bytes, 0xa5, sizeof bytes);
        char *buf = row[12] ? NULL : bytes + 4;
        if (uv_err_name_r(err, buf, n) != buf) return 4;
        if (fwrite(bytes, 1, sizeof bytes, stdout) != sizeof bytes) return 5;
    }
    return ferror(stdin) || fflush(stdout) == EOF;
}
