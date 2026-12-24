#include "../../race.h"
#ifdef FORM_add_big
#define add_big(xs, ys, n) add_big(xs, n, ys, n, n).first
#elif defined FORM_add_big_to
/* The sum goes to a buffer of its own, with the carry behind it. */
#define add_big(xs, ys, n) (add_big_to(to, n + 1, xs, n, ys, n), to[n])
#else
uint64_t add_big(uint64_t *restrict xs, const uint64_t *restrict ys, size_t n);
#endif

#ifdef FORM_add_big_to
#define APART 1
#else
#define APART 0
#endif

const size_t sizes[3] = {1024, 65536, 1048576}, counted = 256;
static uint64_t *xs, *ys, *to;
static size_t n;
static uint64_t out;

void prepare(size_t size) { n = size; to = xs = room(8 * n); ys = room(8 * n); for (size_t i = 0; i < n; i++) { xs[i] = next(); ys[i] = i % 5 ? next() : ~xs[i]; } if (APART) { to = room(8 * (n + 1)); memcpy(to, xs, 8 * n); } }
/* The others add to `xs`, so the next run adds to the last sum. */
void reset(void) { if (APART) memcpy(xs, to, 8 * n); }
void run(void) { out = add_big(xs, ys, n); }
size_t items(void) { return n; }
uint64_t answer(void) { return digest(to, 8 * n) + out; }
