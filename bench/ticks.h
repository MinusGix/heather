/* How long something takes, in cycles. */
#pragma once
#include <stdint.h>
#include <x86intrin.h>

static uint64_t ticks(void) { unsigned aux; _mm_lfence(); uint64_t t = __rdtscp(&aux); _mm_lfence(); return t; }

/* The fewest ticks for a chain of 16 * n additions, each of which waits for the one before. */
static uint64_t adds(uint64_t n) {
    uint64_t best = UINT64_MAX;
    for (int i = 0; i < 12; i++) {
        uint64_t x = 0, y = 3, left = n, t = ticks();
        __asm__ volatile("1: .rept 16; add %2, %0; .endr; dec %1; jnz 1b" : "+r"(x), "+r"(left) : "r"(y));
        t = ticks() - t;
        if (t < best) best = t;
    }
    return best;
}

/* Ticks for 4096 cycles. The clock of the processor changes, and the ticks don't. Asking for the time takes
 * some ticks itself, so this is the difference between two chains. */
static uint64_t chain(void) { return adds(512) - adds(256); }
