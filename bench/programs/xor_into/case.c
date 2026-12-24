#include "../../race.h"
#ifdef HEATHER
#define xor_into(out, key, n) xor_into(out, n, key, n, n)
#else
void xor_into(uint8_t *restrict out, const uint8_t *restrict key, size_t n);
#endif

const size_t sizes[3] = {16384, 524288, 16777216}, counted = 256;
static uint8_t *out, *key;
static size_t n;

void prepare(size_t size) { n = size; out = room(n); key = room(n); for (size_t i = 0; i < n; i++) { out[i] = (uint8_t)next(); key[i] = (uint8_t)next(); } }
void reset(void) {}
void run(void) { xor_into(out, key, n); }
size_t items(void) { return n; }
uint64_t answer(void) { if (n > 9) xor_into(out + 3, key, n - 9); return digest(out, n); }
