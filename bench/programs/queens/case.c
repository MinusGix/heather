#include "../../race.h"
#ifndef HEATHER
uint64_t queens(uint32_t n);
#endif

/* The size is the board's, and an item is a queen that is set. Sizes above 13 are for `check`. */
const size_t sizes[3] = {8, 10, 12}, counted = 6;
static uint32_t n;
static size_t set;
static uint64_t out;

static void count(uint32_t all, uint32_t down, uint32_t left, uint32_t right, uint32_t rows) {
    for (uint32_t free = all & ~(down | left | right); free; free &= free - 1) {
        uint32_t queen = free & -free;
        set++;
        if (rows > 1) count(all, down | queen, (left | queen) << 1, (right | queen) >> 1, rows - 1);
    }
}
void prepare(size_t size) { n = size > 13 ? size % 10 : size; set = 0; count((1u << n) - 1, 0, 0, 0, n); }
void reset(void) {}
void run(void) { out = queens(n); }
size_t items(void) { return set; }
uint64_t answer(void) { return out; }
