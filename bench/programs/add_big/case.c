#include "../../race.h"
#ifdef HEATHER
#define add_big(xs, ys, n) add_big(xs, n, ys, n, n).first
#else
uint64_t add_big(uint64_t *restrict xs, const uint64_t *restrict ys, size_t n);
#endif

const size_t sizes[3] = {1024, 65536, 1048576}, counted = 256;
static uint64_t *xs, *ys;
static size_t n;
static uint64_t out;

void prepare(size_t size) { n = size; xs = room(8 * n); ys = room(8 * n); for (size_t i = 0; i < n; i++) { xs[i] = next(); ys[i] = i % 5 ? next() : ~xs[i]; } }
void reset(void) {}
void run(void) { out = add_big(xs, ys, n); }
size_t items(void) { return n; }
uint64_t answer(void) { return digest(xs, 8 * n) + out; }
