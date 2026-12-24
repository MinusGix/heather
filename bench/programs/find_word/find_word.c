#define _GNU_SOURCE
#include <stddef.h>
#include <stdint.h>
#include <string.h>

size_t find_word(const uint8_t *word, const uint8_t *xs, size_t m, size_t n) {
    const uint8_t *found = memmem(xs, n, word, m);
    return found ? (size_t)(found - xs) : n;
}
