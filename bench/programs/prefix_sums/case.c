#include "../../race.h"
#ifdef HEATHER
#define prefix_sums(xs, n) prefix_sums(xs, n, n)
#else
void prefix_sums(uint32_t *xs, size_t n);
#endif

const size_t sizes[3] = {4096, 131072, 4194304}, counted = 256;
static uint32_t *xs;
static size_t n;

void prepare(size_t size) { n = size; xs = room(4 * n); for (size_t i = 0; i < n; i++) xs[i] = (uint32_t)next(); }
void reset(void) {}
void run(void) { prefix_sums(xs, n); }
size_t items(void) { return n; }
uint64_t answer(void) { return digest(xs, 4 * n); }
