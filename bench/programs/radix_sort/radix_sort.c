#include <stddef.h>
#include <stdint.h>
#include <string.h>

static void pass(uint32_t *to, const uint32_t *from, uint32_t *places, unsigned shift, size_t n) {
    memset(places, 0, 256 * sizeof *places);
    for (size_t i = 0; i < n; i++) places[(uint8_t)(from[i] >> shift)]++;
    uint32_t sum = 0;
    for (int b = 0; b < 256; b++) {
        uint32_t count = places[b];
        places[b] = sum;
        sum += count;
    }
    for (size_t i = 0; i < n; i++) to[places[(uint8_t)(from[i] >> shift)]++] = from[i];
}

void radix_sort(uint32_t *xs, uint32_t *other, uint32_t *places, size_t n) {
    pass(other, xs, places, 0, n);
    pass(xs, other, places, 8, n);
    pass(other, xs, places, 16, n);
    pass(xs, other, places, 24, n);
}
