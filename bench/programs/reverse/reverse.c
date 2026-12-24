#include <stddef.h>
#include <stdint.h>

void reverse(uint32_t *xs, size_t n) {
    for (size_t i = 0; i < n / 2; i++) {
        uint32_t x = xs[i];
        xs[i] = xs[n - 1 - i];
        xs[n - 1 - i] = x;
    }
}
