#include <stddef.h>
#include <stdint.h>

void interpreter(const uint32_t *code, uint64_t *r, size_t n, uint64_t steps) {
    size_t at = 0;
    for (; at < n && steps; steps--) {
        uint32_t i = code[at++];
        uint8_t a = i >> 8, b = i >> 16, c = i >> 24;
        switch ((uint8_t)i) {
        case 0: return;
        case 1: r[a] = i >> 16; break;
        case 2: r[a] = r[b] + r[c]; break;
        case 3: r[a] = r[b] - r[c]; break;
        case 4: r[a] = r[b] * r[c]; break;
        case 5: r[a] = r[b] ^ r[c]; break;
        case 6: r[a] = r[b] >> (r[c] & 63); break;
        case 7: if (r[a] < r[b]) at = c; break;
        case 8: if (r[a] == 0) at = c; break;
        default: at = c;
        }
    }
}
