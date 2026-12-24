#include "../../race.h"
#ifdef FORM_merge
#define merge(to, xs, n, ys, m) merge(to, n + m, xs, n, ys, m)
#else
void merge(uint32_t *restrict to, const uint32_t *xs, size_t n, const uint32_t *ys, size_t m);
#endif

const size_t sizes[3] = {4096, 131072, 2097152}, counted = 256;
static uint32_t *xs, *ys, *to;
static size_t n, m;

void prepare(size_t size) {
    n = size / 2; m = size - n; xs = room(4 * n); ys = room(4 * m); to = room(4 * size);
    uint32_t last = 0;
    for (size_t i = 0; i < n; i++) xs[i] = last += (uint32_t)(next() % 1000);
    last = 0;
    for (size_t i = 0; i < m; i++) ys[i] = last += (uint32_t)(next() % 1000);
}
void reset(void) {}
void run(void) { merge(to, xs, n, ys, m); }
size_t items(void) { return n + m; }
uint64_t answer(void) { return digest(to, 4 * (n + m)); }
