#include "../../race.h"
#ifdef HEATHER
#ifdef FORM_bubble_pass_always
#define bubble_pass bubble_pass_always
#endif
#define PASS(xs, n) if (n) bubble_pass(xs, n, n)
#else
void bubble_pass(uint32_t *xs, size_t n);
#define PASS bubble_pass
#endif

const size_t sizes[3] = {4096, 131072, 2097152}, counted = 256;
static uint32_t *xs, *was;
static size_t n;

void prepare(size_t size) { n = size; xs = room(4 * n); was = room(4 * n); for (size_t i = 0; i < n; i++) was[i] = (uint32_t)next(); }
/* The same numbers in another order, so that no processor can learn the way. */
void reset(void) { for (size_t i = 0; i < n && n; i++) { size_t j = i + next() % (n - i); uint32_t x = was[i]; was[i] = was[j]; was[j] = x; } memcpy(xs, was, 4 * n); }
void run(void) { PASS(xs, n); }
size_t items(void) { return n; }
uint64_t answer(void) { return digest(xs, 4 * n); }
