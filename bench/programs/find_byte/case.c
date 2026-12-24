#include "../../race.h"
#ifdef HEATHER
#define find_byte(xs, n, c) find_byte(xs, n, n, c)
#else
size_t find_byte(const uint8_t *xs, size_t n, uint8_t c);
#endif

const size_t sizes[3] = {16384, 524288, 16777216}, counted = 256;
static uint8_t *xs;
static size_t n;
static uint64_t out;

/* The byte is the last one. */
void prepare(size_t size) { n = size; xs = room(n); for (size_t i = 0; i < n; i++) xs[i] = (uint8_t)(next() % 255); if (n) xs[n - 1] = 255; }
void reset(void) {}
void run(void) { out = find_byte(xs, n, 255); }
size_t items(void) { return n; }
uint64_t answer(void) { return out * 1000 + find_byte(xs, n, 7) * 10 + (n ? find_byte(xs, n - 1, 255) : 0); }
