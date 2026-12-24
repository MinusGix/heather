#include "../../race.h"
#ifdef HEATHER
#define count_words(xs, table, n, mask) count_words(xs, n, table, 2 * (mask + 1), n, mask)
#else
void count_words(const uint64_t *xs, uint64_t *table, size_t n, size_t mask);
#endif

/* One word in four is new, and half of the places are free at the end. */
const size_t sizes[3] = {4096, 65536, 2097152}, counted = 256;
static uint64_t *xs, *table;
static size_t n, places;

void prepare(size_t size) {
    n = size; places = 2;
    while (places < n / 2) places *= 2;
    xs = room(8 * n); table = room(16 * places);
    size_t distinct = places / 2;
    uint64_t salt = next();
    for (size_t i = 0; i < n; i++) xs[i] = (next() % distinct + salt) * 0xd6e8feb86659fd93;
}
void reset(void) { memset(table, 0, 16 * places); }
void run(void) { count_words(xs, table, n, places - 1); }
size_t items(void) { return n; }
uint64_t answer(void) { return digest(table, 16 * places); }
