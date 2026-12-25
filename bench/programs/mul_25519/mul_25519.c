#include <stdint.h>

typedef unsigned __int128 wide;

/* A product mod 2^255 - 19, in five limbs of 51 bits. They may be a little larger, up to 2^54. */
void mul_25519(uint64_t *restrict to, const uint64_t *x, const uint64_t *y) {
    const uint64_t mask = (1ull << 51) - 1;
    uint64_t x0 = x[0], x1 = x[1], x2 = x[2], x3 = x[3], x4 = x[4];
    uint64_t y0 = y[0], y1 = y[1], y2 = y[2], y3 = y[3], y4 = y[4];
    uint64_t w1 = 19 * y1, w2 = 19 * y2, w3 = 19 * y3, w4 = 19 * y4;
    wide t0 = (wide)x0 * y0 + (wide)x1 * w4 + (wide)x2 * w3 + (wide)x3 * w2 + (wide)x4 * w1;
    wide t1 = (wide)x0 * y1 + (wide)x1 * y0 + (wide)x2 * w4 + (wide)x3 * w3 + (wide)x4 * w2;
    wide t2 = (wide)x0 * y2 + (wide)x1 * y1 + (wide)x2 * y0 + (wide)x3 * w4 + (wide)x4 * w3;
    wide t3 = (wide)x0 * y3 + (wide)x1 * y2 + (wide)x2 * y1 + (wide)x3 * y0 + (wide)x4 * w4;
    wide t4 = (wide)x0 * y4 + (wide)x1 * y3 + (wide)x2 * y2 + (wide)x3 * y1 + (wide)x4 * y0;
    t1 += (uint64_t)(t0 >> 51);
    t2 += (uint64_t)(t1 >> 51);
    t3 += (uint64_t)(t2 >> 51);
    t4 += (uint64_t)(t3 >> 51);
    uint64_t r0 = ((uint64_t)t0 & mask) + 19 * (uint64_t)(t4 >> 51);
    to[0] = r0 & mask;
    to[1] = ((uint64_t)t1 & mask) + (r0 >> 51);
    to[2] = (uint64_t)t2 & mask;
    to[3] = (uint64_t)t3 & mask;
    to[4] = (uint64_t)t4 & mask;
}
