#include <stddef.h>
#include <stdint.h>

void copy_bytes(uint8_t *restrict to, const uint8_t *restrict from, size_t n) {
    for (size_t i = 0; i < n; i++) to[i] = from[i];
}
