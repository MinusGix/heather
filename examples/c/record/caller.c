/* Exercise the implementation contract with real gz_state objects,
   then use the public API on an actual stream. The caller is separate
   from the library. No inlining across the library boundary. */
#include "gzguts.h"
#include <limits.h>
#include <stdio.h>

static int query(int mode, int value) {
    gz_state s;
    s.mode = mode;
    if (mode == GZ_READ)
        s.past = value;
    return gzeof(&s.x) == (mode == GZ_READ ? value : 0);
}

int main(int argc, char **argv) {
    int edges[] = {INT_MIN, -1, 0, 1, INT_MAX};
    if (argc != 2 || gzeof(NULL) != 0)
        return 1;
    for (int mode = -32768; mode <= 32767; ++mode)
        if (!query(mode, -33))
            return 2;
    if (!query(INT_MIN, 1) || !query(INT_MAX, 1))
        return 3;
    for (size_t i = 0; i < sizeof(edges) / sizeof(*edges); ++i)
        if (!query(GZ_READ, edges[i]))
            return 4;

    /* Reading exactly the last byte is distinct from reading past it. */
    gzFile f = gzopen(argv[1], "wb");
    if (f == NULL || gzwrite(f, "a", 1) != 1 || gzeof(f) || gzclose(f) != Z_OK)
        return 5;
    f = gzopen(argv[1], "rb");
    char ch;
    if (f == NULL || gzeof(f) || gzread(f, &ch, 1) != 1 || ch != 'a' || gzeof(f))
        return 6;
    if (gzread(f, &ch, 1) != 0 || gzeof(f) != 1 || gzclose(f) != Z_OK)
        return 7;
    puts("65548 gzeof calls passed");
    return 0;
}
