#include "../../race.h"
/* `( *([a-z]+|[0-9]+(\.[0-9]+)?))*`: words and numbers with spaces between them. */
enum { DEAD, START, POINT, WORD, WHOLE, PART, STATES, ACCEPTS = WORD };
#ifdef HEATHER
#define automaton(table, xs, n) automaton(table[0], 256 * STATES, xs, n, n, STATES, ACCEPTS)
#else
size_t automaton(const uint8_t (*table)[256], const uint8_t *xs, size_t n, size_t states, size_t accepts);
#define automaton(table, xs, n) automaton((const uint8_t (*)[256])table, xs, n, STATES, ACCEPTS)
#endif

const size_t sizes[3] = {16384, 524288, 16777216}, counted = 1024;
static uint8_t (*table)[256];
static uint8_t *xs;
static size_t n;
static uint64_t out;

void prepare(size_t size) {
    n = size; table = room(256 * STATES); xs = room(n);
    memset(table, DEAD, 256 * STATES);
    for (int s = START; s < STATES; s++) {
        if (s != POINT) { table[s][' '] = START; for (int b = 'a'; b <= 'z'; b++) table[s][b] = WORD; }
        for (int b = '0'; b <= '9'; b++) table[s][b] = s == POINT || s == PART ? PART : WHOLE;
    }
    table[WHOLE]['.'] = POINT;
    for (size_t i = 0; i < n; ) {
        uint64_t r = next();
        size_t length = r % 9 + 1;
        int kind = r >> 8 & 3;
        for (size_t k = 0; k < length && i < n; k++) xs[i++] = kind ? 'a' + (r >> 16) * (k + 1) % 26 : '0' + (r >> 16) * (k + 1) % 10;
        if (!kind && r >> 10 & 1 && i + 1 < n) { xs[i++] = '.'; xs[i++] = '0' + r % 10; }
        if (i < n) xs[i++] = ' ';
    }
}
void reset(void) {}
void run(void) { out = automaton(table, xs, n); }
size_t items(void) { return n; }
uint64_t answer(void) { return out; }
