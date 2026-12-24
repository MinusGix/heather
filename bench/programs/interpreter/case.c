#include "../../race.h"
#ifdef HEATHER
#define interpreter(code, r, n, steps) interpreter(code, n, r, 256, n, steps)
#else
void interpreter(const uint32_t *code, uint64_t *r, size_t n, uint64_t steps);
#endif

#define DO(what, a, b, c) ((uint32_t)(c) << 24 | (b) << 16 | (a) << 8 | (what))
/* Mix a number again and again, and count how often its highest bit is set. An item is one instruction. */
static const uint32_t program[] = {
    DO(7, 1, 2, 2),     /* 0: if r1 < r2, go to 2 */
    DO(0, 0, 0, 0),     /* 1: stop */
    DO(4, 4, 4, 5),     /* 2: r4 = r4 * r5 */
    DO(5, 4, 4, 1),     /* 3: r4 = r4 ^ r1 */
    DO(6, 6, 4, 7),     /* 4: r6 = r4 >> r7 */
    DO(5, 4, 4, 6),     /* 5: r4 = r4 ^ r6 */
    DO(6, 8, 4, 9),     /* 6: r8 = r4 >> r9 */
    DO(8, 8, 0, 9),     /* 7: if r8 is 0, go to 9 */
    DO(2, 10, 10, 3),   /* 8: r10 = r10 + r3 */
    DO(2, 1, 1, 3),     /* 9: r1 = r1 + r3 */
    DO(9, 0, 0, 0),     /* 10: go to 0 */
};
enum { LONG = sizeof program / sizeof *program };
const size_t sizes[3] = {4096, 65536, 1048576}, counted = 1024;
static uint32_t *code;
static uint64_t *r;
static size_t n;

void prepare(size_t size) { n = size; code = room(sizeof program); memcpy(code, program, sizeof program); r = room(8 * 256); memset(r, 0, 8 * 256); }
/* The numbers go on where the last run stopped, so no processor can learn them. */
void reset(void) { r[1] = 0; r[2] = n; r[3] = 1; r[5] = 0x9e3779b97f4a7c15; r[7] = 29; r[9] = 63; }
void run(void) { interpreter(code, r, LONG, n); }
size_t items(void) { return n; }
uint64_t answer(void) { return digest(r, 8 * 256); }
