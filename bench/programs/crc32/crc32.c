#include <stddef.h>
#include <stdint.h>

/* One step of the polynomial. An entry of the table takes eight. */
#define STEP(c) ((c) >> 1 ^ ((c) & 1 ? 0xedb88320u : 0))
static uint32_t table[256];
__attribute__((constructor)) static void fill(void) {
    for (uint32_t k = 0; k < 256; k++) {
        uint32_t c = k;
        for (int i = 0; i < 8; i++) c = STEP(c);
        table[k] = c;
    }
}

uint32_t crc32(const uint8_t *xs, size_t n) {
    uint32_t crc = 0xffffffff;
    for (size_t i = 0; i < n; i++) crc = crc >> 8 ^ table[(crc ^ xs[i]) & 0xff];
    return ~crc;
}
