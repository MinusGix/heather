#include <stddef.h>
#include <stdint.h>

void insertion_sort(uint32_t *xs, size_t n) {
    for (size_t i = 0; i < n; i++) {
        uint32_t x = xs[i];
        size_t j = i;
        while (j > 0 && xs[j - 1] > x) {
            xs[j] = xs[j - 1];
            j--;
        }
        xs[j] = x;
    }
}
