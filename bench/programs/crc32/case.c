#include "../../race.h"
#ifdef FORM_crc32_lent
static uint32_t table[256];
#define crc32(xs, n) crc32_lent(table, 256, xs, n)
#elif !defined HEATHER
uint32_t crc32(const uint8_t *xs, size_t n);
#endif

const size_t sizes[3] = {16384, 524288, 16777216}, counted = 256;
static uint8_t *xs;
static size_t n;
static uint64_t out;

void prepare(size_t size) {
#ifdef FORM_crc32_lent
    for (uint32_t k = 0; k < 256; k++) { table[k] = k; for (int i = 0; i < 8; i++) table[k] = table[k] >> 1 ^ (table[k] & 1 ? 0xedb88320 : 0); }
#endif
    n = size; xs = room(n); for (size_t i = 0; i < n; i++) xs[i] = (uint8_t)next();
}
void reset(void) {}
void run(void) { out = crc32(xs, n); }
size_t items(void) { return n; }
uint64_t answer(void) { return out; }
