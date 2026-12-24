#include "../../race.h"
#ifdef HEATHER
#define sieve(xs, n) sieve(xs, n, n)
#else
void sieve(uint8_t *xs, size_t n);
#endif

const size_t sizes[3] = {16384, 524288, 16777216}, counted = 1024;
static uint8_t *xs;
static size_t n;

void prepare(size_t size) { n = size; xs = room(n); }
void reset(void) { memset(xs, 0, n); }
void run(void) { sieve(xs, n); }
size_t items(void) { return n; }
uint64_t answer(void) { return digest(xs, n); }
