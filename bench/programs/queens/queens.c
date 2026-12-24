#include <stdint.h>

static uint64_t place(uint32_t all, uint32_t down, uint32_t left, uint32_t right, uint32_t rows) {
    uint64_t count = 0;
    for (uint32_t free = all & ~(down | left | right); free; free &= free - 1) {
        uint32_t queen = free & -free;
        count += rows <= 1 ? 1 : place(all, down | queen, (left | queen) << 1, (right | queen) >> 1, rows - 1);
    }
    return count;
}

uint64_t queens(uint32_t n) { return place((1u << n) - 1, 0, 0, 0, n); }
