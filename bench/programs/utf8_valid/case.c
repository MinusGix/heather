#include "../../race.h"
#ifdef HEATHER
#define utf8_valid(xs, n) utf8_valid(xs, n, n)
#else
bool utf8_valid(const uint8_t *xs, size_t n);
#endif

const size_t sizes[3] = {16384, 524288, 16777216}, counted = 1024;
static uint8_t *xs;
static size_t n;
static bool out;

static size_t put(uint8_t *to, uint32_t c) {
    if (c < 0x80) { to[0] = (uint8_t)c; return 1; }
    if (c < 0x800) { to[0] = (uint8_t)(0xc0 | c >> 6); to[1] = (uint8_t)(0x80 | (c & 63)); return 2; }
    if (c < 0x10000) { to[0] = (uint8_t)(0xe0 | c >> 12); to[1] = (uint8_t)(0x80 | (c >> 6 & 63)); to[2] = (uint8_t)(0x80 | (c & 63)); return 3; }
    to[0] = (uint8_t)(0xf0 | c >> 18); to[1] = (uint8_t)(0x80 | (c >> 12 & 63)); to[2] = (uint8_t)(0x80 | (c >> 6 & 63)); to[3] = (uint8_t)(0x80 | (c & 63));
    return 4;
}
/* Text where nine letters of ten are ASCII, and the others take two to four bytes. */
void prepare(size_t size) {
    n = size; xs = room(n);
    for (size_t i = 0; i < n;) {
        uint64_t r = next();
        uint32_t c = r % 10 || n - i < 4 ? 32 + (uint32_t)(r >> 8) % 95 : r % 30 < 20 ? 0x80 + (uint32_t)(r >> 8) % 0x780 : r % 30 < 29 ? 0x1000 + (uint32_t)(r >> 8) % 0x5000 : 0x10000 + (uint32_t)(r >> 8) % 0x50000;
        i += put(xs + i, c);
    }
}
void reset(void) {}
void run(void) { out = utf8_valid(xs, n); }
size_t items(void) { return n; }
/* The text is valid. Then change one byte, 64 times. */
uint64_t answer(void) {
    uint64_t all = out;
    for (int k = 0; k < (n < 4096 ? 64 : 1) && n; k++) { size_t i = next() % n; uint8_t was = xs[i]; xs[i] = (uint8_t)(128 + next() % 128); all = all << 1 ^ all >> 60 ^ utf8_valid(xs, n); xs[i] = was; }
    return all;
}
