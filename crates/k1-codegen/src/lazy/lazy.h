#ifndef K1_LAZY_H
#define K1_LAZY_H
#include <stdint.h>
#include <stddef.h>
typedef struct { uint32_t kind, code, x, y; } K1Cell;
/* Counts are in cells. Peak is the maximum occupied in one semispace.
 * Live is the largest surviving graph observed at a collection. */
typedef struct {
    uint64_t result, allocated;
    size_t peak, live, collections;
} K1Stats;
/* Supply disjoint input, scratch and stats. Returns 0 on success,
 * 1 on insufficient space, 2 on arithmetic overflow, 3 on invalid input
 * or a demanded trap. Only success writes a meaningful result. */
int k1_bytes(const uint8_t *bytes, size_t len, K1Cell *space, size_t capacity, K1Stats *stats);
#endif
