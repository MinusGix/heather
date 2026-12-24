#include "../../race.h"
#ifdef HEATHER
#define hash_probe(keys, mask, key) hash_probe(keys, mask + 1, mask, key)
#else
size_t hash_probe(const uint64_t *keys, size_t mask, uint64_t key);
#endif

/* Three of five places are taken, and half of the lookups find their key. */
const size_t sizes[3] = {2048, 65536, 2097152}, counted = 1024;
enum { LOOKUPS = 65536, EACH = 1024 };
static uint64_t *keys, *asked;
static size_t mask, from, each;
static uint64_t out;

void prepare(size_t size) {
    size_t places = 1;
    while (places < size) places *= 2;
    mask = places - 1; from = 0; each = size == counted ? 32 : EACH;
    keys = room(8 * places); asked = room(8 * LOOKUPS);
    memset(keys, 0, 8 * places);
    size_t full = places * 3 / 5, k = 0;
    for (size_t i = 0; i < full; i++) {
        uint64_t key = next() | 1;
        size_t at = key * 0x9e3779b97f4a7c15 >> 32 & mask;
        while (keys[at]) at = (at + 1) & mask;
        keys[at] = key;
        if (i % (full / (LOOKUPS / 2) + 1) == 0 && k < LOOKUPS / 2) asked[k++] = key;
    }
    size_t known = k;
    while (k < LOOKUPS) { asked[k] = k & 1 && known ? asked[next() % known] : next() | 1; k++; }
    for (size_t i = LOOKUPS - 1; i > 0; i--) { size_t j = next() % (i + 1); uint64_t x = asked[i]; asked[i] = asked[j]; asked[j] = x; }
}
void reset(void) { from = (from + EACH) % LOOKUPS; }
void run(void) { out = 0; for (size_t i = 0; i < each; i++) out = out * 3 + hash_probe(keys, mask, asked[from + i]); }
size_t items(void) { return each; }
uint64_t answer(void) { return out; }
