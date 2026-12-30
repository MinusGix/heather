#include <stddef.h>
#include <stdint.h>

size_t find_byte(const uint8_t *xs, size_t n, uint8_t c) {
    size_t i = 0;
    while (i < n) {
        if (xs[i] != c)
            i++;
        else
            return i;
    }
    return i;
}
