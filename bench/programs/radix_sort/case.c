#include "../../race.h"
#ifdef HEATHER
#define radix_sort(xs, other, places, n) radix_sort(xs, n, other, n, places, 256, (uint32_t)n)
#else
void radix_sort(uint32_t *xs, uint32_t *other, uint32_t *places, size_t n);
#endif

const size_t sizes[3] = {4096, 131072, 1048576}, counted = 1024;
static uint32_t *xs, *was, *other, *places;
static size_t n;

void prepare(size_t size) { n = size; places = room(4 * 256); xs = room(4 * n); was = room(4 * n); other = room(4 * n); for (size_t i = 0; i < n; i++) was[i] = (uint32_t)next(); }
void reset(void) { memcpy(xs, was, 4 * n); }
void run(void) { radix_sort(xs, other, places, n); }
size_t items(void) { return n; }
uint64_t answer(void) { return digest(xs, 4 * n); }
