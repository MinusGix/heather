#include "../../race.h"
#include <stdlib.h>
#ifdef HEATHER
#define lz4(to, m, xs, n) lz4_into(to, m, xs, n, m, n)
#else
ptrdiff_t lz4(uint8_t *restrict to, size_t m, const uint8_t *restrict xs, size_t n);
#endif

const size_t sizes[3] = {16384, 262144, 8388608}, counted = 1024;
static uint8_t *xs, *to;
static size_t n, m;

static uint8_t *put_length(uint8_t *at, size_t length) { for (; length >= 255; length -= 255) *at++ = 255; *at++ = (uint8_t)length; return at; }
static uint8_t *put_part(uint8_t *at, const uint8_t *plain, size_t some, size_t back, size_t same) {
    *at++ = (uint8_t)((some < 15 ? some : 15) << 4 | (!same ? 0 : same - 4 < 15 ? same - 4 : 15));
    if (some >= 15) at = put_length(at, some - 15);
    memcpy(at, plain, some); at += some;
    if (same) { *at++ = (uint8_t)back; *at++ = (uint8_t)(back >> 8); if (same - 4 >= 15) at = put_length(at, same - 19); }
    return at;
}
/* Text of 512 words, of which some come much more often than others, and a plain encoder: it takes the last place that began with the same 4 bytes. */
void prepare(size_t size) {
    m = size;
    uint8_t words[512][12], *text = malloc(m + 16), *made = malloc(m + m / 255 + 32), *at = made;
    for (int w = 0; w < 512; w++) { words[w][0] = (uint8_t)(2 + next() % 9); for (int k = 1; k < 12; k++) words[w][k] = (uint8_t)('a' + next() % 26); }
    for (size_t i = 0; i < m; ) { uint64_t r = next(); const uint8_t *w = words[(r % 512) * (r >> 9 & 511) / 512]; for (int k = 1; k <= w[0] && i < m; k++) text[i++] = w[k]; if (i < m) text[i++] = ' '; }
    static uint32_t seen[65536];
    memset(seen, 0, sizeof seen);
    size_t from = 0, i = 0;
    while (i + 12 < m) {
        uint32_t four, then;
        memcpy(&four, text + i, 4);
        uint32_t *place = &seen[four * 2654435761u >> 16];
        size_t before = *place;
        *place = (uint32_t)i + 1;
        if (!before || i + 1 - before > 65535 || (memcpy(&then, text + before - 1, 4), then != four)) { i++; continue; }
        size_t back = i + 1 - before, same = 4;
        while (i + same + 5 < m && text[i + same] == text[i + same - back]) same++;
        at = put_part(at, text + from, i - from, back, same);
        i += same; from = i;
    }
    at = put_part(at, text + from, m - from, 0, 0);
    n = (size_t)(at - made);
    xs = room(n); memcpy(xs, made, n); to = room(m);
    free(text); free(made);
}
void reset(void) { memset(to, 0, m); }
void run(void) { lz4(to, m, xs, n); }
size_t items(void) { return m; }
uint64_t answer(void) { return digest(to, m); }
