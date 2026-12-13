// Link with distance.s, row_distance.s, masks.s and scan.s. With --bench,
// measure both single-pair calls and reuse across many texts.
#define _POSIX_C_SOURCE 200809L
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <time.h>

typedef uint64_t kernel(const uint8_t *, uint64_t, const uint8_t *, uint64_t);
extern kernel distance, row_distance;
extern void masks(uint64_t *, uint64_t, const uint8_t *, uint64_t);
extern uint64_t scan(const uint64_t *, uint64_t, const uint8_t *, uint64_t, uint64_t);

// An independent two-row reference. Each test has at most 64 pattern bytes.
static uint64_t reference(const uint8_t *p, uint64_t m, const uint8_t *s, uint64_t n) {
    uint64_t rows[2][65];
    for (unsigned i = 0; i <= m; ++i) rows[0][i] = i;
    for (unsigned j = 1; j <= n; ++j) {
        uint64_t *old = rows[(j-1) & 1], *next = rows[j & 1];
        next[0] = j;
        for (unsigned i = 1; i <= m; ++i) {
            uint64_t best = old[i-1] + (p[i-1] != s[j-1]);
            if (old[i] + 1 < best) best = old[i] + 1;
            if (next[i-1] + 1 < best) best = next[i-1] + 1;
            next[i] = best;
        }
    }
    return rows[n & 1][m];
}

static unsigned cases;
static void check(const uint8_t *p, unsigned m, const uint8_t *s, unsigned n) {
    uint64_t want = reference(p, m, s, n);
    uint64_t got = distance(p, m, s, n), row = row_distance(p, m, s, n);
    uint64_t table[256] = {0};
    masks(table, 256, p, m);
    uint64_t prepared = scan(table, 256, s, n, m);
    if (got != want || row != want || prepared != want) {
        fprintf(stderr, "case %u lengths %u %u: expected %llu, Myers %llu, row %llu, prepared %llu\n",
                cases, m, n, (unsigned long long)want, (unsigned long long)got, (unsigned long long)row,
                (unsigned long long)prepared);
        exit(1);
    }
    ++cases;
}

// Leading 1 is a sentinel, remaining bits encode the bytes 0 and 255.
static unsigned binary(uint8_t *p, unsigned x) {
    unsigned n = 0;
    while (x > 1) { p[n++] = (x & 1) ? 255 : 0; x >>= 1; }
    return n;
}

static unsigned random_word(void) {
    static uint32_t seed = 42;
    seed ^= seed << 13;
    seed ^= seed >> 17;
    seed ^= seed << 5;
    return seed;
}

static uint64_t now(void) {
    struct timespec t;
    if (clock_gettime(CLOCK_MONOTONIC, &t)) exit(2);
    return (uint64_t)t.tv_sec * 1000000000 + t.tv_nsec;
}

// Match the other kernels' calling convention for the repeated-pattern run.
static uint64_t prepared_table[256];
static uint64_t reuse(const uint8_t *p, uint64_t m, const uint8_t *s, uint64_t n) {
    (void)p;
    return scan(prepared_table, 256, s, n, m);
}

static void bench(unsigned m, unsigned n, int repeated) {
    enum { pairs = 128 };
    uint8_t patterns[pairs][64], texts[pairs][512];
    for (unsigned k = 0; k < pairs; ++k) {
        if (repeated && k) memcpy(patterns[k], patterns[0], m);
        else for (unsigned i = 0; i < m; ++i) patterns[k][i] = random_word() % 26;
        for (unsigned i = 0; i < n; ++i) texts[k][i] = random_word() % 26;
        check(patterns[k], m, texts[k], n);
    }
    kernel *fns[] = { distance, row_distance, reference };
    const char *names[] = { "Myers", "row", "C" };
    unsigned rounds = 16 + 100000 / (m * n);
    unsigned count = 3;
    if (repeated) {
        memset(prepared_table, 0, sizeof prepared_table);
        masks(prepared_table, 256, patterns[0], m);
        count = 2;
        fns[1] = reuse;
        names[0] = "rebuild";
        names[1] = "reuse";
        rounds = 125000 / n;
    }
    uint64_t best[] = { UINT64_MAX, UINT64_MAX, UINT64_MAX }, expected = 0;
    for (unsigned sample = 0; sample < 6; ++sample) {
        for (unsigned slot = 0; slot < count; ++slot) {
            unsigned f = (sample + slot) % count;
            uint64_t sum = 0, start = now();
            for (unsigned r = 0; r < rounds; ++r)
                for (unsigned k = 0; k < pairs; ++k)
                    sum += fns[f](patterns[k], m, texts[k], n);
            uint64_t elapsed = now() - start;
            if (!sample && !slot) expected = sum;
            if (sum != expected) exit(3);
            if (elapsed < best[f]) best[f] = elapsed;
        }
    }
    printf("%2u x %3u bytes", m, n);
    for (unsigned f = 0; f < count; ++f)
        printf("   %s %.1f ns/pair", names[f], (double)best[f] / (rounds * pairs));
    puts("");
}

// Exercise both paths of the fused table guard. Include the first
// out-of-range byte in the backing storage so a stray write is visible.
static void short_tables(void) {
    const uint8_t pattern[] = {255, 0, 254, 1, 0, 255};
    for (unsigned n = 0; n <= 256; ++n) {
        uint64_t got[256], want[256];
        for (unsigned k = 0; k < 256; ++k) got[k] = want[k] = UINT64_C(1) << 63;
        for (unsigned i = 0; i < sizeof pattern; ++i)
            if (pattern[i] < n) want[pattern[i]] |= UINT64_C(1) << i;
        masks(got, n, pattern, sizeof pattern);
        if (memcmp(got, want, sizeof got)) {
            fprintf(stderr, "wrong mask update at table length %u\n", n);
            exit(1);
        }

        // Unrepresented pattern bytes cannot match anything. Use a
        // sentinel absent from the text for the independent row oracle.
        // Poison the backing slots to catch a lookup past the given end.
        const uint8_t text[] = {0, 255, 254, 1, 0, 255, 1};
        uint8_t visible[sizeof pattern];
        for (unsigned i = 0; i < sizeof pattern; ++i)
            visible[i] = pattern[i] < n ? pattern[i] : 42;
        for (unsigned k = n; k < 256; ++k) got[k] = UINT64_MAX;
        if (scan(got, n, text, sizeof text, sizeof pattern) !=
            reference(visible, sizeof visible, text, sizeof text)) {
            fprintf(stderr, "wrong scan at table length %u\n", n);
            exit(1);
        }
    }
}

int main(int argc, char **argv) {
    short_tables();
    uint8_t p[64], s[512];
    check((const uint8_t *)"kitten", 6, (const uint8_t *)"sitting", 7);
    for (unsigned x = 1; x < 256; ++x) {
        unsigned m = binary(p, x);
        for (unsigned y = 1; y < 256; ++y) check(p, m, s, binary(s, y));
    }
    // Carry across the whole word, then mismatch just the high bit.
    memset(p, 255, sizeof p);
    memset(s, 255, sizeof s);
    check(p, 64, s, 64);
    s[63] = 0;
    check(p, 64, s, 64);
    check(p, 64, s, 0);
    check(p, 0, s, 512);
    for (unsigned i = 0; i < 10000; ++i) {
        unsigned m = i % 3 ? random_word() % 65 : 64;
        unsigned n = random_word() % 513;
        unsigned alphabet = 1u << (i % 9);
        for (unsigned k = 0; k < m; ++k) p[k] = random_word() % alphabet;
        for (unsigned k = 0; k < n; ++k) s[k] = random_word() % alphabet;
        check(p, m, s, n);
    }
    printf("%u cases passed\n", cases);
    if (argc == 2 && !strcmp(argv[1], "--bench")) {
        for (int repeated = 0; repeated <= 1; ++repeated) {
            puts(repeated ? "One pattern, 128 texts" : "128 independent pairs");
            bench(8, 8, repeated);
            bench(16, 32, repeated);
            bench(64, 64, repeated);
            bench(64, 512, repeated);
        }
    }
    return 0;
}
