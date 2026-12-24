#include "../../race.h"
#ifdef FORM_count_bits_by_hand
#define count_bits count_bits_by_hand
#elif !defined HEATHER
uint64_t count_bits(const uint64_t *xs, size_t n);
#endif

const size_t sizes[3] = {2048, 65536, 2097152}, counted = 256;
static uint64_t *xs;
static size_t n;
static uint64_t out;

void prepare(size_t size) { n = size; xs = room(8 * n); for (size_t i = 0; i < n; i++) xs[i] = next(); }
void reset(void) {}
void run(void) { out = count_bits(xs, n); }
size_t items(void) { return n; }
uint64_t answer(void) { return out; }
