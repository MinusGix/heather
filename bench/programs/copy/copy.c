#include <stddef.h>
#include <stdint.h>
#include <string.h>

void copy(uint8_t *restrict to, const uint8_t *restrict from, size_t n) { memcpy(to, from, n); }
