#include <stddef.h>
#include <stdint.h>

uint32_t checksum_by_hand(const uint32_t *xs, size_t n) {
    uint32_t total = 0;
    for (size_t i = 0; i < n; i++) total += xs[i];
    return total;
}
