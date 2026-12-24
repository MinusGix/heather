#include <stddef.h>
#include <stdint.h>

uint64_t sum_in_lanes(const uint32_t *xs, size_t n) {
    uint64_t total = 0;
    for (size_t i = 0; i < n; i++) total += xs[i];
    return total;
}
