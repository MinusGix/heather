#include "../../race.h"
#ifndef HEATHER
uint64_t fnv1a(const uint8_t *xs, size_t n);
#endif

const size_t sizes[3] = {16384, 524288, 16777216}, counted = 256;
static uint8_t *xs;
static size_t n;
static uint64_t out;

void prepare(size_t size) { n = size; xs = room(n); for (size_t i = 0; i < n; i++) xs[i] = (uint8_t)next(); }
void reset(void) {}
void run(void) { out = fnv1a(xs, n); }
size_t items(void) { return n; }
uint64_t answer(void) { return out; }
