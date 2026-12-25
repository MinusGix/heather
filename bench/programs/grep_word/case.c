#include "../../race.h"
#ifdef HEATHER
#define grep_word(xs, n) grep_word(xs, n, n)
#else
size_t grep_word(const uint8_t *xs, size_t n);
#endif

const size_t sizes[3] = {16384, 524288, 16777216}, counted = 1024;
static uint8_t *xs;
static size_t n;
static uint64_t out;

/* Lines of about 50 letters. In one of 60 places for a word there is `cat`, and in as many a longer word with `cat` in it. */
void prepare(size_t size) {
    static const char *const cats[4] = {"cat", "cats", "concat", "cat_1"};
    n = size; xs = room(n);
    for (size_t i = 0; i < n; ) {
        uint64_t r = next();
        const char *cat = (r >> 8) % 30 ? "" : cats[(r >> 16) % 2 ? 0 : (r >> 17) % 4];
        if (*cat) while (*cat && i < n) xs[i++] = *cat++;
        else for (size_t k = 0; k <= r % 7 && i < n; k++) xs[i++] = 'a' + (r >> 24) * (k + 1) % 26;
        if (i < n) xs[i++] = (r >> 40) % 10 ? (r >> 44) % 16 ? ' ' : '.' : '\n';
    }
}
void reset(void) {}
void run(void) { out = grep_word(xs, n); }
size_t items(void) { return n; }
/* Also each text without its last bytes, so that the last line has no newline, and the word is the end of the text. */
uint64_t answer(void) {
    uint64_t all = out;
    for (size_t k = 1; k <= 60 && k <= n; k++) all = all * 1000003 + grep_word(xs, n - k);
    return all;
}
