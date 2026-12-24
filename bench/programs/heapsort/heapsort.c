#include <stddef.h>
#include <stdint.h>

/* Let the word at `i` sink below the larger ones, among the first `m`. */
static void sink(uint32_t *xs, size_t i, size_t m) {
    while (2 * i + 1 < m) {
        size_t k = 2 * i + 1;
        if (k + 1 < m && xs[k] < xs[k + 1]) k++;
        uint32_t x = xs[i];
        if (x >= xs[k]) return;
        xs[i] = xs[k];
        xs[k] = x;
        i = k;
    }
}

void heapsort(uint32_t *xs, size_t n) {
    for (size_t i = n >> 1; i > 0;) sink(xs, --i, n);
    for (size_t m = n; m > 1;) {
        m--;
        uint32_t x = xs[0];
        xs[0] = xs[m];
        xs[m] = x;
        sink(xs, 0, m);
    }
}
