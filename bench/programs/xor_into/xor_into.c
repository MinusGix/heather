#include <stddef.h>
#include <stdint.h>

void xor_into(uint8_t *restrict out, const uint8_t *restrict key, size_t n) {
    for (size_t i = 0; i < n; i++) out[i] ^= key[i];
}
