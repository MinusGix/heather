#include <stddef.h>
#include <stdint.h>

/* Let the word at `i` sink below the larger ones, among the first `m`. */
static void sink(uint64_t *xs, size_t i, size_t m) {
    while (2 * i + 1 < m) {
        size_t k = 2 * i + 1;
        if (k + 1 < m && xs[k] < xs[k + 1]) k++;
        uint64_t x = xs[i];
        if (x >= xs[k]) return;
        xs[i] = xs[k];
        xs[k] = x;
        i = k;
    }
}

static void sort(uint64_t *xs, size_t n) {
    for (size_t i = n >> 1; i > 0;) sink(xs, --i, n);
    for (size_t m = n; m > 1;) {
        m--;
        uint64_t x = xs[0];
        xs[0] = xs[m];
        xs[m] = x;
        sink(xs, 0, m);
    }
}

static uint32_t root(uint32_t *parents, uint32_t x) {
    while (parents[x] != x) {
        uint32_t up = parents[x];
        parents[x] = parents[up];
        x = up;
    }
    return x;
}

size_t kruskal(const uint32_t *restrict cost, const uint32_t *restrict a, const uint32_t *restrict b, uint32_t *restrict parents, uint64_t *restrict keys, size_t m, size_t n) {
    for (size_t i = 0; i < m; i++) keys[i] = (uint64_t)cost[i] << 32 | i;
    sort(keys, m);
    for (size_t i = 0; i < n; i++) parents[i] = i;
    size_t count = 0;
    for (size_t i = 0; i < m; i++) {
        uint32_t road = keys[i], x = root(parents, a[road]), y = root(parents, b[road]);
        if (x != y) {
            parents[x] = y;
            keys[count++] = road;
        }
    }
    return count;
}
