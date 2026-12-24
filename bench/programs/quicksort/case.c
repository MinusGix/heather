#include "../../race.h"
#ifdef HEATHER
#define quicksort(xs, n) quicksort(xs, n, n)
#else
void quicksort(uint32_t *xs, size_t n);
#endif

const size_t sizes[3] = {4096, 131072, 1048576}, counted = 256;
static uint32_t *xs, *was;
static size_t n;

void prepare(size_t size) { n = size; xs = room(4 * n); was = room(4 * n); for (size_t i = 0; i < n; i++) was[i] = (uint32_t)next(); }
/* The same numbers in another order, so that no processor can learn the way. */
void reset(void) { for (size_t i = 0; i < n && n; i++) { size_t j = i + next() % (n - i); uint32_t x = was[i]; was[i] = was[j]; was[j] = x; } memcpy(xs, was, 4 * n); }
void run(void) { quicksort(xs, n); }
size_t items(void) { return n; }
uint64_t answer(void) { return digest(xs, 4 * n); }
