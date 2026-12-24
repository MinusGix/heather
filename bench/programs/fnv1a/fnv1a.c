#include <stddef.h>
#include <stdint.h>

uint64_t fnv1a(const uint8_t *xs, size_t n) {
    uint64_t h = 0xcbf29ce484222325;
    for (size_t i = 0; i < n; i++) h = (h ^ xs[i]) * 0x100000001b3;
    return h;
}
