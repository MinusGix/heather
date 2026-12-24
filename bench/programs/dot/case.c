#include "../../race.h"
#ifdef HEATHER
#define dot(xs, ys, n) dot(xs, n, ys, n, n)
#else
uint64_t dot(const uint32_t *xs, const uint32_t *ys, size_t n);
#endif

const size_t sizes[3] = {4096, 65536, 2097152}, counted = 256;
static uint32_t *xs, *ys;
static size_t n;
static uint64_t out;

void prepare(size_t size) { n = size; xs = room(4 * n); ys = room(4 * n); for (size_t i = 0; i < n; i++) { xs[i] = (uint32_t)next(); ys[i] = (uint32_t)next(); } }
void reset(void) {}
void run(void) { out = dot(xs, ys, n); }
size_t items(void) { return n; }
uint64_t answer(void) { return out; }
