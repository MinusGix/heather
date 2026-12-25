#include "../../race.h"
#ifdef HEATHER
#define mul_25519(to, x, y) mul_25519(to, 5, x, 5, y, 5)
#else
void mul_25519(uint64_t *restrict to, const uint64_t *x, const uint64_t *y);
#endif

/* So many products, each of the last result with the next number, as when an inverse is computed. The numbers are 40 KB and 2.5 MB. */
const size_t sizes[3] = {1024, 65536, 0}, counted = 32;
static uint64_t *ys, z[2][5];
static size_t n;
static const uint64_t mask = (1ull << 51) - 1;

void prepare(size_t size) { n = size; ys = room(n * 40); for (size_t i = 0; i < 5 * n; i++) ys[i] = next() & mask; }
void reset(void) { for (size_t i = 0; i < 5; i++) z[0][i] = 0x123456789ABC + i; }
void run(void) { for (size_t i = 0; i < n; i++) mul_25519(z[~i & 1 ? 1 : 0], z[i & 1], ys + 5 * i); }
size_t items(void) { return n; }

/* The same number can have different limbs, so this is about the one below 2^255 - 19. */
uint64_t answer(void) {
    uint64_t r[5], c;
    memcpy(r, z[n & 1], sizeof r);
    for (int round = 0; round < 3; round++) {
        for (int i = 0; i < 4; i++) { r[i + 1] += r[i] >> 51; r[i] &= mask; }
        r[0] += 19 * (r[4] >> 51); r[4] &= mask;
    }
    /* Is it at least 2^255 - 19? Then adding 19 reaches 2^255. */
    c = (r[0] + 19) >> 51;
    for (int i = 1; i < 5; i++) c = (r[i] + c) >> 51;
    r[0] += 19 * c;
    for (int i = 0; i < 4; i++) { r[i + 1] += r[i] >> 51; r[i] &= mask; }
    r[4] &= mask;
    return digest(r, sizeof r);
}
