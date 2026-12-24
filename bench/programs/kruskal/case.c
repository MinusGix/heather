#include "../../race.h"
#ifdef FORM_kruskal
#error "write how C calls this form"
#elif defined FORM_kruskal_lists
/* The number of roads comes behind the keys. */
#define kruskal(cost, a, b, parents, keys, m, n) (kruskal_lists(cost, m, a, m, b, m, parents, n, keys, m + 1, m, n), (size_t)keys[m])
#else
size_t kruskal(const uint32_t *restrict cost, const uint32_t *restrict a, const uint32_t *restrict b, uint32_t *restrict parents, uint64_t *restrict keys, size_t m, size_t n);
#endif

const size_t sizes[3] = {1024, 32768, 1048576}, counted = 256;
static uint32_t *cost, *a, *b, *parents;
static uint64_t *keys;
static size_t roads, towns, count;

/* Four roads for each town, some of them from a town to itself. */
void prepare(size_t size) {
    roads = size; towns = size / 4 + 1;
    cost = room(4 * roads); a = room(4 * roads); b = room(4 * roads); parents = room(4 * towns); keys = room(8 * (roads + 1));
    for (size_t i = 0; i < roads; i++) { cost[i] = (uint32_t)next(); a[i] = next() % towns; b[i] = next() % towns; }
}
/* The same costs on other roads, so that no processor can learn the way. */
void reset(void) { for (size_t i = 0; i < roads; i++) { size_t j = i + next() % (roads - i); uint32_t x = cost[i]; cost[i] = cost[j]; cost[j] = x; } }
void run(void) { count = kruskal(cost, a, b, parents, keys, roads, towns); }
size_t items(void) { return roads; }
uint64_t answer(void) { return digest(keys, 8 * count) + count; }
