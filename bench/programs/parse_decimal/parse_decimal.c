#include <stdbool.h>
#include <stddef.h>
#include <stdint.h>

/* False if there is something else than digits, or the number doesn't fit. */
bool parse_decimal(const uint8_t *xs, size_t n, uint64_t *out) {
    uint64_t total = 0;
    if (n == 0) return false;
    for (size_t i = 0; i < n; i++) {
        uint8_t digit = (uint8_t)(xs[i] - '0');
        if (digit >= 10) return false;
        if (total > UINT64_MAX / 10 || (total == UINT64_MAX / 10 && digit > UINT64_MAX % 10)) return false;
        total = total * 10 + digit;
    }
    *out = total;
    return true;
}
