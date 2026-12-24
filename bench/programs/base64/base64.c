#include <stddef.h>
#include <stdint.h>

static const char letters[] = "ABCDEFGHIJKLMNOPQRSTUVWXYZabcdefghijklmnopqrstuvwxyz0123456789+/";

/* 3 * n bytes become 4 * n letters. */
void base64(uint8_t *restrict to, const uint8_t *restrict xs, size_t n) {
    for (size_t i = 0; i < n; i++) {
        uint8_t a = xs[3 * i], b = xs[3 * i + 1], c = xs[3 * i + 2];
        to[4 * i] = (uint8_t)letters[a >> 2];
        to[4 * i + 1] = (uint8_t)letters[(a & 3) << 4 | b >> 4];
        to[4 * i + 2] = (uint8_t)letters[(b & 15) << 2 | c >> 6];
        to[4 * i + 3] = (uint8_t)letters[c & 63];
    }
}
