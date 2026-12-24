#include <stddef.h>
#include <stdint.h>

/* A length starts with 4 bits. If they are 15, bytes follow that are added, up to one that isn't 255. */
static size_t length(const uint8_t *xs, size_t n, size_t *i, size_t start) {
    if (start == 15) {
        while (*i < n && xs[*i] == 255) { start += 255; ++*i; }
        if (*i < n) start += xs[(*i)++];
    }
    return start;
}

/* How many bytes came out, or -1 if the block is broken or the room too small. */
ptrdiff_t lz4(uint8_t *restrict to, size_t m, const uint8_t *restrict xs, size_t n) {
    size_t i = 0, o = 0;
    while (i < n) {
        uint8_t token = xs[i++];
        size_t plain = length(xs, n, &i, token >> 4);
        if (plain > n - i || plain > m - o) return -1;
        for (size_t k = 0; k < plain; k++) to[o + k] = xs[i + k];
        o += plain; i += plain;
        if (i == n) break;
        if (n - i <= 2) return -1;
        size_t back = xs[i] | xs[i + 1] << 8;
        i += 2;
        size_t same = length(xs, n, &i, token & 15) + 4;
        if (back == 0 || back > o || same > m - o) return -1;
        for (size_t k = 0; k < same; k++) to[o + k] = to[o + k - back];
        o += same;
    }
    return o;
}
