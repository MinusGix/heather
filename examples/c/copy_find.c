/* Link this caller with the two separate benchmark translation units. */
#include <stddef.h>
#include <stdint.h>

void copy_bytes(uint8_t *restrict to, const uint8_t *restrict from, size_t n);
size_t find_byte(const uint8_t *xs, size_t n, uint8_t c);

size_t copy_find(uint8_t *to, const uint8_t *from, size_t n, uint8_t c) {
    copy_bytes(to, from, n);
    return find_byte(to, n, c);
}
