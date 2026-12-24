#include "../../race.h"
#ifdef HEATHER
#define copy_bytes(to, from, n) copy_bytes(to, n, from, n, n)
#else
void copy_bytes(uint8_t *restrict to, const uint8_t *restrict from, size_t n);
#endif

const size_t sizes[3] = {16384, 524288, 16777216}, counted = 256;
static uint8_t *from, *to;
static size_t n;

void prepare(size_t size) { n = size; from = room(n); to = room(n); for (size_t i = 0; i < n; i++) from[i] = (uint8_t)next(); }
void reset(void) {}
void run(void) { copy_bytes(to, from, n); }
size_t items(void) { return n; }
uint64_t answer(void) { return digest(to, n); }
