#include "../../race.h"
#ifdef HEATHER
#define levenshtein(row, xs, n, ys, m) levenshtein(row, m + 1, xs, n, ys, m)
#else
uint32_t levenshtein(uint32_t *restrict row, const uint8_t *xs, size_t n, const uint8_t *ys, size_t m);
#endif

const size_t sizes[3] = {128, 1024, 0}, counted = 32;
static uint8_t *xs, *ys;
static uint32_t *row;
static size_t n;
static uint64_t out;

/* Words of four letters, and one in eight is another in the second string. */
void prepare(size_t size) { n = size; xs = room(n); ys = room(n); row = room(4 * n + 4); for (size_t i = 0; i < n; i++) { xs[i] = 'a' + next() % 4; ys[i] = next() % 8 ? xs[i] : 'a' + next() % 4; } }
void reset(void) {}
void run(void) { out = levenshtein(row, xs, n, ys, n); }
/* One entry of the table. */
size_t items(void) { return n * n; }
uint64_t answer(void) { return out; }
