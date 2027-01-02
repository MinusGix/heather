#include <stddef.h>
#include <stdint.h>

uint32_t score(const uint8_t *items, size_t n) {
    uint32_t s = 7;
    for (size_t i = 0; i < n; i++)
        s = 32 * s + (items[i] + s);
    return s;
}
