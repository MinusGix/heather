// Link this same caller against the benchmarks, either replacement, or both.
#include <stddef.h>
#include <stdint.h>
#include <stdio.h>

size_t find_byte(const uint8_t *xs, size_t n, uint8_t c);
uint32_t checksum(const uint32_t *xs, size_t n);

int main(void) {
    if (find_byte(NULL, 0, 0) != 0 || checksum(NULL, 0) != 0) return 1;
    uint8_t bytes[257];
    uint32_t words[257];
    uint32_t sum = 0;
    size_t cases = 2;
    for (size_t n = 1; n <= sizeof bytes; n++) {
        words[n - 1] = UINT32_MAX - (uint32_t)n;
        sum += words[n - 1];
        if (checksum(words, n) != sum) return 2;
        cases++;
        // All positions, including absence, and a later match whenever possible.
        for (size_t k = 0; k <= n; k++) {
            for (size_t i = 0; i < n; i++) bytes[i] = i >= k ? 255 : (uint8_t)(i % 255);
            if (find_byte(bytes, n, 255) != k) return 3;
            cases++;
        }
    }
    printf("%zu calls passed\n", cases);
    return 0;
}
