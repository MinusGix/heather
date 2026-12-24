// What 32 lanes cost, for docs/native/vectors-in-the-source.md. Written by hand: our compiler
// doesn't make this code yet, and nothing builds or tests this file. To run it on x86-64:
//   gcc -O2 -fno-tree-vectorize -o target/lanes examples/compiler-sketch/lanes.c && target/lanes
#include <immintrin.h>
#include <stdint.h>
#include <stdio.h>
#include <string.h>
#include <x86intrin.h>

typedef uint8_t u8;
typedef uint64_t u64;
#define ROUTINE __attribute__((noinline)) static u64
#define AVX2 __attribute__((target("avx2,bmi")))
// Keeps gcc from changing the loop around a value.
#define KEEP(x) __asm__("" : "+x"(x))
#define KEEP_WORD(x) __asm__("" : "+r"(x))

static __m128i load(const u8 *p) { return _mm_loadu_si128((const __m128i *)p); }

static u8 together(__m128i a) {
    a = _mm_sad_epu8(a, _mm_setzero_si128());
    return (u8)(_mm_cvtsi128_si64(a) + _mm_cvtsi128_si64(_mm_unpackhi_epi64(a, a)));
}

static u64 sum_rest(const u8 *p, u64 i, u64 n, u8 total) {
    for (; i < n; i++) { total += p[i]; KEEP_WORD(i); }
    return total;
}

ROUTINE sum_one(const u8 *p, u64 n, u8 c) { return sum_rest(p, 0, n, 0); }

ROUTINE sum_two_registers(const u8 *p, u64 n, u8 c) {
    u64 i = 0;
    __m128i a = _mm_setzero_si128(), b = a;
    for (; n - i >= 32; i += 32) { a = _mm_add_epi8(a, load(p + i)); b = _mm_add_epi8(b, load(p + i + 16)); KEEP(a); KEEP(b); }
    return sum_rest(p, i, n, together(_mm_add_epi8(a, b)));
}

// The same, and then 8 at a time for what is left.
ROUTINE sum_then_eights(const u8 *p, u64 n, u8 c) {
    u64 i = 0;
    __m128i a = _mm_setzero_si128(), b = a;
    for (; n - i >= 32; i += 32) { a = _mm_add_epi8(a, load(p + i)); b = _mm_add_epi8(b, load(p + i + 16)); KEEP(a); KEEP(b); }
    a = _mm_add_epi8(a, b);
    for (; n - i >= 8; i += 8) { a = _mm_add_epi8(a, _mm_loadl_epi64((const __m128i *)(p + i))); KEEP(a); }
    return sum_rest(p, i, n, together(a));
}

AVX2 ROUTINE sum_one_register(const u8 *p, u64 n, u8 c) {
    u64 i = 0;
    __m256i a = _mm256_setzero_si256();
    for (; n - i >= 32; i += 32) { a = _mm256_add_epi8(a, _mm256_loadu_si256((const __m256i *)(p + i))); KEEP(a); }
    u8 total = together(_mm_add_epi8(_mm256_castsi256_si128(a), _mm256_extracti128_si256(a, 1)));
    _mm256_zeroupper();
    return sum_rest(p, i, n, total);
}

static u64 find_rest(const u8 *p, u64 i, u64 n, u8 c) {
    for (; i < n; i++) if (p[i] == c) return i;
    return n;
}

ROUTINE find_one(const u8 *p, u64 n, u8 c) { return find_rest(p, 0, n, c); }

ROUTINE find_two_registers(const u8 *p, u64 n, u8 c) {
    u64 i = 0;
    __m128i all = _mm_set1_epi8(c);
    for (; n - i >= 32; i += 32) {
        unsigned low = _mm_movemask_epi8(_mm_cmpeq_epi8(all, load(p + i)));
        unsigned high = _mm_movemask_epi8(_mm_cmpeq_epi8(all, load(p + i + 16)));
        if (low | high << 16) return i + __builtin_ctz(low | high << 16);
    }
    return find_rest(p, i, n, c);
}

AVX2 ROUTINE find_one_register(const u8 *p, u64 n, u8 c) {
    u64 i = 0;
    __m256i all = _mm256_set1_epi8(c);
    for (; n - i >= 32; i += 32) {
        unsigned found = _mm256_movemask_epi8(_mm256_cmpeq_epi8(all, _mm256_loadu_si256((const __m256i *)(p + i))));
        if (found) return i + _tzcnt_u32(found);
    }
    return find_rest(p, i, n, c);
}

ROUTINE find_c_library(const u8 *p, u64 n, u8 c) {
    const u8 *at = memchr(p, c, n);
    return at ? (u64)(at - p) : n;
}

int main(void) {
    static u8 room[1 << 16];
    struct { const char *name; u64 (*run)(const u8 *, u64, u8), (*same)(const u8 *, u64, u8); } all[] = {
        {"sum, one at a time", sum_one, sum_one}, {"sum, two of 128 bits", sum_two_registers, sum_one},
        {"sum, and eights", sum_then_eights, sum_one}, {"sum, one of 256 bits", sum_one_register, sum_one},
        {"find, one at a time", find_one, find_one}, {"find, two of 128 bits", find_two_registers, find_one},
        {"find, one of 256 bits", find_one_register, find_one}, {"find, C library", find_c_library, find_one}};
    const u64 sizes[] = {8, 31, 64, 4096};
    volatile u64 sink = 0;
    for (int i = 0; i < 1 << 16; i++) room[i] = (i * 7 + (i >> 8)) % 200;
    const u8 *p = room + 64;
    printf("%-24s%8d%8d%8d%8d  bytes. Ticks for one call\n", "", 8, 31, 64, 4096);
    for (unsigned k = 0; k < sizeof all / sizeof *all; k++) {
        for (u64 n = 0; n < 300; n++) {
            u8 c = n % 3 ? p[n / 2] : 250;
            if (all[k].run(p, n, c) != all[k].same(p, n, c)) { printf("%s is wrong at %lu\n", all[k].name, n); return 1; }
        }
        printf("%-24s", all[k].name);
        for (int s = 0; s < 4; s++) {
            double best = 1e18;
            int calls = sizes[s] > 1000 ? 20 : 200;
            for (int again = 0; again < 400; again++) {
                unsigned core;
                u64 start = __rdtscp(&core);
                for (int r = 0; r < calls; r++) sink += all[k].run(p, sizes[s], 250);
                double ticks = (double)(__rdtscp(&core) - start) / calls;
                if (ticks < best) best = ticks;
            }
            printf("%8.0f", best);
        }
        puts("");
    }
}
