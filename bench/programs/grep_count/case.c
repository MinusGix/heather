#include "../../race.h"
#ifdef HEATHER
#define grep_count(xs, n) grep_count(xs, n, n)
#else
size_t grep_count(const uint8_t *xs, size_t n);
#endif

const size_t sizes[3] = {16384, 524288, 16777216}, counted = 1024;
static uint8_t *xs;
static size_t n;
static uint64_t out;

/* Lines of about 40 letters: words, a number in every other line, and a point in one of three numbers. */
void prepare(size_t size) {
    n = size; xs = room(n);
    for (size_t i = 0; i < n; ) {
        uint64_t r = next();
        size_t length = r % 7 + 1;
        int number = (r >> 8) % 12 == 0, point = (r >> 16) % 3 == 0;
        for (size_t k = 0; k < length && i < n; k++) xs[i++] = number ? '0' + (r >> 24) * (k + 1) % 10 : 'a' + (r >> 24) * (k + 1) % 26;
        if (number && point && i + 1 < n) { xs[i++] = '.'; xs[i++] = '0' + r % 10; }
        if (i < n) xs[i++] = (r >> 40) % 8 ? (r >> 44) % 16 ? ' ' : '.' : '\n';
    }
}
void reset(void) {}
void run(void) { out = grep_count(xs, n); }
size_t items(void) { return n; }
/* Also each text without its last bytes, so that the last line has no newline. */
uint64_t answer(void) {
    uint64_t all = out;
    for (size_t k = 1; k <= 12 && k <= n; k++) all = all * 1000003 + grep_count(xs, n - k);
    return all;
}
