#include "../../race.h"
#include <stdio.h>
#ifdef HEATHER
static inline bool parse(const uint8_t *xs, size_t n, uint64_t *out) { struct parse_decimal_result r = parse_decimal(xs, n, n); *out = r.value; return r.way; }
#else
bool parse_decimal(const uint8_t *xs, size_t n, uint64_t *out);
#define parse parse_decimal
#endif

/* Numbers of 1 to 20 digits, each in 24 bytes. The last byte is its length. */
const size_t sizes[3] = {600, 20000, 600000}, counted = 64;
static uint8_t *xs;
static size_t n;
static uint64_t out;

void prepare(size_t size) {
    n = size; xs = room(24 * n);
    for (size_t i = 0; i < n; i++) {
        char *to = (char *)xs + 24 * i;
        uint64_t r = next();
        int length = snprintf(to, 23, "%lu", r >> r % 64);
        /* One in 200 has a letter, and one in 200 is too large. */
        if (r / 64 % 200 == 0) to[r / 12800 % (uint64_t)length] = 'x';
        if (r / 64 % 200 == 1) length = snprintf(to, 23, "18446744073709551%lu", 610 + r / 12800 % 12);
        to[23] = (char)length;
    }
}
void reset(void) {}
void run(void) { out = 0; for (size_t i = 0; i < n; i++) { uint64_t x; out = out * 3 + (parse(xs + 24 * i, xs[24 * i + 23], &x) ? x : 1); } }
size_t items(void) { return n; }
uint64_t answer(void) { return out; }
