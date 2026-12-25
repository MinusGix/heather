#define _GNU_SOURCE
#include <stddef.h>
#include <stdint.h>
#include <string.h>

static int in_word(uint8_t x) { return (x >= '0' && x <= '9') || (x >= 'A' && x <= 'Z') || x == '_' || (x >= 'a' && x <= 'z'); }

/* Lines with \bcat\b in them. */
size_t grep_word(const uint8_t *xs, size_t n) {
    const uint8_t *at = xs, *end = xs + n;
    size_t count = 0;
    while ((at = memmem(at, end - at, "cat", 3))) {
        if ((at == xs || !in_word(at[-1])) && (at + 3 == end || !in_word(at[3]))) {
            count++;
            at = memchr(at, '\n', end - at);
            if (!at) break;
        } else at++;
    }
    return count;
}
