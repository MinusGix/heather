#include <stddef.h>
#include <stdint.h>

static uint32_t smaller(uint32_t a, uint32_t b) { return a < b ? a : b; }

/* `row` has room for m + 1 numbers. */
uint32_t levenshtein(uint32_t *restrict row, const uint8_t *xs, size_t n, const uint8_t *ys, size_t m) {
    for (size_t j = 0; j <= m; j++) row[j] = (uint32_t)j;
    for (size_t i = 0; i < n; i++) {
        uint32_t corner = (uint32_t)i, left = corner + 1;
        row[0] = left;
        for (size_t j = 0; j < m; j++) {
            uint32_t above = row[j + 1];
            left = smaller(smaller(above, left) + 1, corner + (xs[i] != ys[j]));
            row[j + 1] = left;
            corner = above;
        }
    }
    return row[m];
}
