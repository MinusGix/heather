#include "../../race.h"
#ifdef HEATHER
#define find_word(word, xs, m, n) find_word(word, m, xs, n, m, n)
#else
size_t find_word(const uint8_t *word, const uint8_t *xs, size_t m, size_t n);
#endif

const size_t sizes[3] = {16384, 524288, 16777216}, counted = 1024;
static const uint8_t word[] = "theorem";
enum { LENGTH = sizeof word - 1 };
static uint8_t *xs;
static size_t n;
static uint64_t out;

/* Words of random letters with spaces between them. The word that is looked for comes last. */
void prepare(size_t size) {
    n = size; xs = room(n);
    for (size_t i = 0; i < n; i++) { uint64_t r = next(); xs[i] = r % 6 ? 'a' + (r >> 8) % 26 : ' '; }
    if (n >= LENGTH) memcpy(xs + n - LENGTH, word, LENGTH);
}
void reset(void) {}
void run(void) { out = find_word(word, xs, LENGTH, n); }
size_t items(void) { return n; }
/* Also a word that isn't there, one letter, and a text that is too short. */
uint64_t answer(void) {
    return ((out * 1000003 + find_word((const uint8_t *)"zebra crossing", xs, 14, n)) * 1000003 + find_word(word + 3, xs, 1, n)) * 1000003
        + find_word(word, xs, LENGTH, n ? n - 1 : 0) + find_word(word, xs, LENGTH, n < 3 ? n : 3);
}
