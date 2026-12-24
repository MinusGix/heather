#include <stddef.h>
#include <stdint.h>

uint64_t count_bits(const uint64_t *xs, size_t n) {
    uint64_t total = 0;
    for (size_t i = 0; i < n; i++) total += (uint64_t)__builtin_popcountll(xs[i]);
    return total;
}
