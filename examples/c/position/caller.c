/* Real gz_state objects for the call contract, then a stream with a
   pending seek. Never execute a signed overflow to obtain an oracle. */
#include "gzguts.h"
#include <limits.h>
#include <stdint.h>
#include <stdio.h>

static unsigned calls;

static int check(gzFile f, int64_t expected) {
    ++calls;
    return gztell64(f) == expected;
}

static int query(int mode, int64_t pos, int past, int64_t skip, int64_t expected) {
    gz_state s;
    s.mode = mode;
    if (mode == GZ_READ || mode == GZ_WRITE) {
        s.x.pos = pos;
        s.past = past;
        if (past == 0)
            s.skip = skip;
    }
    return check(&s.x, expected);
}

int main(int argc, char **argv) {
    if (argc != 2 || !check(NULL, -1))
        return 1;
    for (int mode = -32768; mode <= 32767; ++mode)
        if (!query(mode, 37, 0, -48, mode == GZ_READ || mode == GZ_WRITE ? -11 : -1))
            return 2;
    if (!query(INT_MIN, 0, 0, 0, -1) || !query(INT_MAX, 0, 0, 0, -1) ||
        !query(GZ_READ, INT64_MAX - 1, 0, 1, INT64_MAX) ||
        !query(GZ_WRITE, INT64_MIN + 1, 0, -1, INT64_MIN) ||
        !query(GZ_READ, INT64_MIN, 0, INT64_MAX, -1) ||
        !query(GZ_WRITE, INT64_MAX, -1, 0, INT64_MAX) ||
        !query(GZ_READ, INT64_MIN, 1, 0, INT64_MIN))
        return 3;

    gzFile f = gzopen(argv[1], "wb");
    if (f == NULL || !check(f, 0) || gzwrite(f, "ab", 2) != 2 || !check(f, 2))
        return 4;
    if (gzseek64(f, 7, SEEK_SET) != 7 || !check(f, 7) ||
        gzwrite(f, "x", 1) != 1 || !check(f, 8) || gzclose(f) != Z_OK)
        return 5;
    f = gzopen(argv[1], "rb");
    char data[8];
    if (f == NULL || !check(f, 0) || gzread(f, data, 8) != 8 ||
        data[0] != 'a' || data[1] != 'b' || data[7] != 'x' || !check(f, 8))
        return 6;
    for (int i = 2; i < 7; ++i)
        if (data[i] != 0)
            return 7;
    if (gzread(f, data, 1) != 0 || !check(f, 8) || gzrewind(f) != 0 ||
        !check(f, 0) || gzclose(f) != Z_OK)
        return 8;
    printf("%u gztell64 calls passed\n", calls);
    return 0;
}
