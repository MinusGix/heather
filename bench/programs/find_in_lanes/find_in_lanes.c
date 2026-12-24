#include <stddef.h>
#include <stdint.h>

size_t find_in_lanes(const uint8_t *xs, size_t n, uint8_t c) {
    size_t i = 0;
    while (i < n && xs[i] != c) i++;
    return i;
}
