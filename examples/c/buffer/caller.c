/* Check the result and all bytes around the write. The stream tests
   use only small sizes. Extreme values never lead to an allocation. */
#include "gzguts.h"
#include <limits.h>
#include <stddef.h>
#include <stdio.h>
#include <string.h>

static unsigned calls;

static int check(gzFile file, unsigned request, int result) {
    ++calls;
    return gzbuffer(file, request) == result;
}

static int trial(int mode, unsigned allocated, unsigned request) {
    gz_state state;
    unsigned char expected[sizeof(state)];
    unsigned *alias = &state.want;
    memset(&state, 0, sizeof(state));
    state.mode = mode;
    state.size = allocated;
    *alias = 0x76543210u;
    state.x.pos = 10000000001LL;
    state.past = -9;
    state.skip = 43;
    memcpy(expected, &state, sizeof(state));
    int ok = (mode == GZ_READ || mode == GZ_WRITE) && !allocated && request <= UINT_MAX / 2;
    unsigned final = ok ? (request < 8 ? 8 : request) : *alias;
    memcpy(expected + offsetof(gz_state, want), &final, sizeof(final));
    return check(&state.x, request, ok ? 0 : -1) && *alias == final &&
           memcmp(&state, expected, sizeof(state)) == 0;
}

int main(int argc, char **argv) {
    if (argc != 2 || !check(NULL, 8, -1))
        return 1;
    for (unsigned i = 0; i < 65536; i++)
        if (!trial((int)i - 32768, 0, 9) || !trial(GZ_READ, 0, i) ||
            !trial(GZ_WRITE, 0, UINT_MAX / 2 - 32767 + i) ||
            !trial(GZ_WRITE, i + 1, i) ||
            !trial(GZ_READ, i + 1, UINT_MAX - i))
            return 2;

    gzFile file = gzopen(argv[1], "wb");
    if (!file || !check(file, 0, 0) || !check(file, 16, 0) ||
        gzwrite(file, "x", 1) != 1 || !check(file, 32, -1) || gzclose(file) != Z_OK)
        return 3;
    file = gzopen(argv[1], "rb");
    char x;
    if (!file || !check(file, 7, 0) || gzread(file, &x, 1) != 1 ||
        x != 'x' || !check(file, 16, -1) || gzclose(file) != Z_OK)
        return 4;
    printf("%u gzbuffer calls passed\n", calls);
    return 0;
}
