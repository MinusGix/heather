#include "../../race.h"
#ifdef FORM_base64_lent
static const uint8_t letters[] = "ABCDEFGHIJKLMNOPQRSTUVWXYZabcdefghijklmnopqrstuvwxyz0123456789+/";
#define base64(to, xs, n) base64_lent(to, 4 * n, xs, 3 * n, letters, 64)
#elif defined HEATHER
#define base64(to, xs, n) base64(to, 4 * n, xs, 3 * n, n)
#else
void base64(uint8_t *restrict to, const uint8_t *restrict xs, size_t n);
#endif

/* Groups of three bytes. */
const size_t sizes[3] = {4096, 131072, 4194304}, counted = 128;
static uint8_t *xs, *to;
static size_t n;

void prepare(size_t size) { n = size; xs = room(3 * n); to = room(4 * n); for (size_t i = 0; i < 3 * n; i++) xs[i] = (uint8_t)next(); }
void reset(void) {}
void run(void) { base64(to, xs, n); }
size_t items(void) { return 3 * n; }
uint64_t answer(void) { return digest(to, 4 * n); }
