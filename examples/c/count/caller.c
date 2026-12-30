/* Exercise the exact object after certification, with a shift-and-add oracle.
   Compile this translation unit without -mpopcnt. */
#include <stdint.h>
#include <stddef.h>
#include <stdio.h>
#include <string.h>

uint64_t count_bits(const uint64_t *xs, size_t n);

static uint64_t ones(uint64_t x) {
    uint64_t count = 0;
    while (x) {
        count += x & 1;
        x >>= 1;
    }
    return count;
}

int main(void) {
    if (!__builtin_cpu_supports("popcnt")) {
        puts("POPCNT unavailable");
        return 77;
    }
    enum { words = 128 };
    uint64_t xs[words], saved[words];
    if (count_bits(NULL, 0) || count_bits(xs + words, 0)) return 1;
    unsigned calls = 2;
    for (unsigned pass = 0; pass < 3; pass++) {
        for (unsigned i = 0; i < words; i++) {
            uint64_t bit = UINT64_C(1) << (i % 64);
            if (pass == 0) xs[i] = i < 64 ? bit : ~bit;
            if (pass == 1) xs[i] = i % 2 ? UINT64_MAX : 0;
            if (pass == 2) xs[i] = (i + 1) * UINT64_C(0x123456789abcdef);
        }
        memcpy(saved, xs, sizeof xs);
        for (size_t base = 0; base < words; base++) {
            uint64_t expected = 0;
            for (size_t i = base; i < words; i++) {
                expected += ones(saved[i]);
                if (count_bits(xs + base, i - base + 1) != expected) return 2;
                if (memcmp(saved, xs, sizeof xs)) return 3;
                calls++;
            }
        }
    }
    printf("%u population counts passed\n", calls);
    return 0;
}
