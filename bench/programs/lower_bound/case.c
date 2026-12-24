#include "../../race.h"
#ifdef HEATHER
#define lower_bound(xs, n, c) lower_bound(xs, n, n, c)
#else
size_t lower_bound(const uint32_t *xs, size_t n, uint32_t c);
#endif

const size_t sizes[3] = {4096, 131072, 4194304}, counted = 1024;
enum { KEYS = 65536, EACH = 1024 };
static uint32_t *xs, *keys, last;
static size_t n, from;
static uint64_t out;

void prepare(size_t size) {
    n = size; from = 0; last = 0; xs = room(4 * n); keys = room(4 * KEYS);
    for (size_t i = 0; i < n; i++) xs[i] = last += (uint32_t)(next() % 7);
    for (size_t i = 0; i < KEYS; i++) keys[i] = (uint32_t)(next() % (last + 2ull));
}
/* Other keys each time, so that no processor can learn which way each search goes. */
void reset(void) { from = (from + EACH) % KEYS; }
void run(void) { out = 0; for (size_t i = 0; i < (n == counted ? 32 : EACH); i++) out = out * 3 + lower_bound(xs, n, keys[from + i]); }
size_t items(void) { return n == counted ? 32 : EACH; }
uint64_t answer(void) { return out; }
