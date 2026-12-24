#include "../../race.h"
#ifdef FORM_matmul_32
#define matmul_32(to, a, b) matmul_32(to, 1024, a, 1024, b, 1024)
#elif defined FORM_row_by_column
/* The two outer loops are in C, since only the inner one compiles. */
static void matmul_32(uint32_t *to, const uint32_t *a, const uint32_t *b) {
    for (size_t i = 0; i < 32; i++) for (size_t j = 0; j < 32; j++) to[i * 32 + j] = row_by_column(a, 1024, b, 1024, i, j);
}
#else
void matmul_32(uint32_t *restrict to, const uint32_t *a, const uint32_t *b);
#endif

/* 12 KB in all. */
const size_t sizes[3] = {1024, 0, 0}, counted = 1024;
static uint32_t *a, *b, *to;

void prepare(size_t size) { (void)size; a = room(4096); b = room(4096); to = room(4096); for (size_t i = 0; i < 1024; i++) { a[i] = (uint32_t)next(); b[i] = (uint32_t)next(); } }
void reset(void) {}
void run(void) { matmul_32(to, a, b); }
/* One multiplication and addition. */
size_t items(void) { return 32 * 32 * 32; }
uint64_t answer(void) { return digest(to, 4096); }
