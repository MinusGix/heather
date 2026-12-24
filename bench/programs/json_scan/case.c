#include "../../race.h"
#ifdef HEATHER
static inline ptrdiff_t scan(const uint8_t *xs, size_t n) { struct json_scan_result r = json_scan(xs, n, n); return r.way == json_scan_Some ? (ptrdiff_t)r.value : -1; }
#else
ptrdiff_t json_scan(const uint8_t *xs, size_t n);
#define scan json_scan
#endif

const size_t sizes[3] = {16384, 524288, 16777216}, counted = 1024;
static uint8_t *xs;
static size_t n, at;
static ptrdiff_t out;

static void put(const char *s) { while (*s && at < n) xs[at++] = (uint8_t)*s++; }
static void put_string(void) {
    put("\"");
    for (uint64_t r = next(), k = r % 14; k; k--) { r = r * 6364136223846793005 + 1; char c[3] = {(char)('a' + (r >> 40) % 26), 0, 0}; if ((r >> 50) % 40 == 0) { c[0] = '\\'; c[1] = '"'; } put(c); }
    put("\"");
}
/* Objects and lists in each other, with a space after each comma and colon. It is closed when only as many bytes are left as brackets are open, and
 * for some small sizes the text ends too early, which has to give -1. */
void prepare(size_t size) {
    n = size; at = 0; xs = room(n);
    char open[8];
    int depth = 0;
    bool first = true;
    if (n) { put("["); open[depth++] = ']'; }
    while (at + 60 < n) {
        uint64_t r = next();
        if (r % 8 == 0 && depth > 1) { char c[2] = {open[--depth], 0}; put(c); first = false; continue; }
        if (!first) put(", ");
        if (open[depth - 1] == '}') { put_string(); put(": "); }
        first = false;
        switch (r >> 3 & 7) {
        case 0: if (depth < 7) { put("{"); open[depth++] = '}'; first = true; break; } /* fall through */
        case 1: if (depth < 7) { put("["); open[depth++] = ']'; first = true; break; } /* fall through */
        case 2: put("true"); break;
        case 3: put("null"); break;
        case 4: case 5: { char c[2] = {0, 0}; for (int k = 0; k < (int)(r >> 6 & 7) + 1; k++) { c[0] = (char)('1' + (r >> (9 + 4 * k) & 7)); put(c); } break; }
        default: put_string();
        }
    }
    while (at < n && (size_t)depth < n - at) xs[at++] = ' ';
    while (at < n) xs[at++] = (uint8_t)(depth ? open[--depth] : ' ');
}
void reset(void) {}
void run(void) { out = scan(xs, n); }
size_t items(void) { return n; }
uint64_t answer(void) { return (uint64_t)out; }
