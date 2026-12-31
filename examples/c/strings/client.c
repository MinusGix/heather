/* Each record supplies the two offsets, a capacity, a layout and
 * eight bytes. Observe the signed return and the destination array.
 * All layouts go through one call expression in this source. */
#include <stdint.h>
#include <stdio.h>
#include <string.h>
#ifdef _WIN32
#include <fcntl.h>
#include <io.h>
#endif
#include "strscpy.h"

_Static_assert(sizeof(ssize_t) == 8 && sizeof(size_t) == 8, "64-bit results");

int main(void) {
    unsigned char row[12];
#ifdef _WIN32
    if (_setmode(_fileno(stdin), _O_BINARY) < 0 ||
        _setmode(_fileno(stdout), _O_BINARY) < 0) return 1;
#endif
    while (fread(row, 1, sizeof row, stdin) == sizeof row) {
        char input[8], output[8];
        unsigned char response[16] = {0};
        unsigned d = row[0], s = row[1], kind = row[3];
        size_t n = row[2] == 255 ? SIZE_MAX : row[2];
        if (s > 8 || d > 8 || kind > 3) return 2;
        memcpy(input, row + 4, 8);
        if (kind == 0) memcpy(output, input, 8);
        if (kind == 2) memset(output, 0xa5, 8);
        if (kind == 3 && n != 0) return 3;
        if (kind == 1 && (d || s || n != 8 || memchr(input, 0, 7))) return 4;
        if (n == SIZE_MAX) {
            if (s != d || s == 8 || input[7] != 0) return 6;
        } else if (n > 8 - d || n > 8 - s) {
            return 7;
        }

        /* Shared, full write to fresh storage, separate, or null.
         * The driver ensures a readable input through the first NUL
         * or the capacity and space for exactly the bytes written. */
        char *dst = kind == 3 ? NULL : output + d;
        const char *src = kind == 3 ? NULL : kind == 0 ? output + s : input + s;
        ssize_t result = uv__strscpy(dst, src, n);
        memcpy(response, &result, 8);
        if (kind != 3) memcpy(response + 8, output, 8);
        if (fwrite(response, 1, sizeof response, stdout) != sizeof response) return 5;
    }
    return ferror(stdin) || fflush(stdout) == EOF;
}
