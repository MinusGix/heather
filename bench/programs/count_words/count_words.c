#include <stddef.h>
#include <stdint.h>

void count_words(const uint64_t *xs, uint64_t *table, size_t n, size_t mask) {
    for (size_t j = 0; j < n; j++) {
        size_t i = xs[j] * 0x9e3779b97f4a7c15 >> 32 & mask;
        while (table[2 * i + 1] && table[2 * i] != xs[j]) i = (i + 1) & mask;
        table[2 * i] = xs[j];
        table[2 * i + 1]++;
    }
}
