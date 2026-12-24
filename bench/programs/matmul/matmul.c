#include <stddef.h>
#include <stdint.h>

/* Matrices of 32 rows and 32 columns. */
void matmul_32(uint32_t *restrict to, const uint32_t *a, const uint32_t *b) {
    for (size_t i = 0; i < 32; i++) {
        for (size_t j = 0; j < 32; j++) {
            uint32_t total = 0;
            for (size_t k = 0; k < 32; k++) total += a[i * 32 + k] * b[k * 32 + j];
            to[i * 32 + j] = total;
        }
    }
}
