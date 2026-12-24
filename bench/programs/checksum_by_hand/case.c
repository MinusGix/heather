#include "../../race.h"
#ifndef HEATHER
uint32_t checksum_by_hand(const uint32_t *xs, size_t n);
#endif

const size_t sizes[3] = {4096, 131072, 4194304}, counted = 256;
static uint32_t *xs;
static size_t n;
static uint64_t out;

void prepare(size_t size) { n = size; xs = room(4 * n); for (size_t i = 0; i < n; i++) xs[i] = (uint32_t)next(); }
void reset(void) {}
void run(void) { out = checksum_by_hand(xs, n); }
size_t items(void) { return n; }
uint64_t answer(void) { return out; }
