// scripts/bench-native --kernels. Run only after compiling the certified
// assembly and C peers. Timings exclude input generation and validation.
#define _POSIX_C_SOURCE 200809L
#include "kernels.h"
#include <inttypes.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <time.h>
#include <zlib.h>

enum { pairs = 128, max_methods = 7 };
typedef struct {
    const uint8_t *pattern, *text;
    uint64_t m, n;
    uint32_t seed;
    uint64_t expected;
} Input;
typedef uint64_t (*Call)(const Input *);
typedef struct { const char *name; Call call; } Method;
static Input inputs[pairs];
static uint8_t patterns[pairs][64], data[1 << 20];
static int quick;

static uint32_t random_word(void) {
    static uint32_t x = 42;
    x ^= x << 13;
    x ^= x >> 17;
    x ^= x << 5;
    return x;
}

// One external call per input for each implementation, including C.
// Give each prepared path the table made by its own builder.
static uint64_t opt_eq[256], plain_eq[256], c_eq[256];
static uint32_t opt_tab[256], plain_tab[256], c_tab[256];

#define DISTANCE(name, fn) static uint64_t name(const Input *i) { return fn(i->pattern, i->m, i->text, i->n); }
#define SCAN(name, fn, eq) static uint64_t name(const Input *i) { return fn(eq, 256, i->text, i->n, i->m); }
#define CRC(name, fn) static uint64_t name(const Input *i) { return (uint32_t)fn(i->seed, i->text, i->n); }
#define UPDATE(name, fn, tab) static uint64_t name(const Input *i) { return ~fn(tab, 256, i->text, i->n, ~i->seed); }

DISTANCE(myers, opt_distance)
DISTANCE(myers_plain, plain_distance)
DISTANCE(myers_c, c_distance)
DISTANCE(carry_distance, c_distance_carry)
DISTANCE(row, opt_row)
DISTANCE(row_c, c_row)
SCAN(prepared, opt_scan, opt_eq)
SCAN(prepared_plain, plain_scan, plain_eq)
SCAN(prepared_c, c_scan, c_eq)
SCAN(fixed_c, c_scan_fixed, c_eq)
SCAN(keep_c, c_scan_keep, c_eq)
SCAN(carry_c, c_scan_carry, c_eq)
CRC(crc, opt_crc32)
CRC(crc_plain, plain_crc32)
CRC(crc_c, c_crc32)
CRC(crc_zlib, crc32_z)
UPDATE(update, opt_crc_update, opt_tab)
UPDATE(update_plain, plain_crc_update, plain_tab)
UPDATE(update_c, c_crc_update, c_tab)

static const Method fresh[] = {
    {"Heather", myers}, {"no-opt", myers_plain}, {"C Myers", myers_c}, {"C carry", carry_distance},
    {"Heather row", row}, {"C row", row_c}
};
static const Method reuse[] = {
    {"Heather", prepared}, {"no-opt", prepared_plain}, {"C scan", prepared_c}, {"C fixed", fixed_c},
    {"C keep", keep_c}, {"C carry", carry_c}, {"H rebuild", myers}
};
static const Method checksums[] = {
    {"Heather", crc}, {"no-opt", crc_plain}, {"C table", crc_c}, {"H reuse", update},
    {"no-opt reuse", update_plain}, {"C reuse", update_c}, {"zlib", crc_zlib}
};

static uint64_t now(void) {
    struct timespec t;
    if (clock_gettime(CLOCK_MONOTONIC, &t)) { perror("clock_gettime"); exit(2); }
    return (uint64_t)t.tv_sec * 1000000000 + t.tv_nsec;
}

static uint64_t timed(Call call, unsigned count, unsigned rounds, uint64_t expected) {
    uint64_t sum = 0, start = now();
    for (unsigned r = 0; r < rounds; ++r)
        for (unsigned i = 0; i < count; ++i) sum += call(&inputs[i]);
    uint64_t elapsed = now() - start;
    if (sum != expected * rounds) { fputs("timed checksum mismatch\n", stderr); exit(1); }
    return elapsed;
}

#define COUNT(a) (sizeof(a) / sizeof((a)[0]))

static void measure(const char *task, unsigned m, unsigned n, unsigned count, const Method *methods, unsigned size) {
    uint64_t expected = 0;
    for (unsigned i = 0; i < count; ++i) {
        expected += inputs[i].expected;
        for (unsigned j = 0; j < size; ++j) {
            uint64_t got = methods[j].call(&inputs[i]);
            if (got != inputs[i].expected) {
                fprintf(stderr, "%s %u/%u %s input %u got %" PRIu64 ", expected %" PRIu64 "\n",
                        task, m, n, methods[j].name, i, got, inputs[i].expected);
                exit(1);
            }
        }
    }

    // Calibrate separately so a slow row algorithm doesn't starve the
    // faster scans of samples. Every method visits every timing slot.
    unsigned rounds[max_methods], samples = size * (quick ? 1 : 3);
    if (size > max_methods) exit(2);
    for (unsigned j = 0; j < size; ++j) {
        unsigned r = 1;
        while (timed(methods[j].call, count, r, expected) < (quick ? 200000 : 4000000)) r *= 2;
        rounds[j] = r;
    }
    for (unsigned sample = 0; sample < samples; ++sample) {
        for (unsigned slot = 0; slot < size; ++slot) {
            unsigned j = (slot + sample) % size;
            uint64_t elapsed = timed(methods[j].call, count, rounds[j], expected);
            uint64_t calls = (uint64_t)rounds[j] * count;
            printf("%s\t%u\t%u\t%s\t%u\t%u\t%" PRIu64 "\t%" PRIu64 "\n",
                    task, m, n, methods[j].name, sample, slot, calls, elapsed);
        }
    }
}

static void levenshtein(unsigned m, unsigned n, int same) {
    for (unsigned k = 0; k < pairs; ++k) {
        uint8_t *p = patterns[same ? 0 : k], *s = data + k * n;
        if (!same || !k)
            for (unsigned i = 0; i < m; ++i) p[i] = random_word() % 26;
        for (unsigned i = 0; i < n; ++i) s[i] = random_word() % 26;
        inputs[k] = (Input){p, s, m, n, 0, c_row(p, m, s, n)};
    }
    if (!same) {
        measure("distance", m, n, pairs, fresh, COUNT(fresh));
        return;
    }
    memset(opt_eq, 0, sizeof opt_eq);
    memset(plain_eq, 0, sizeof plain_eq);
    memset(c_eq, 0, sizeof c_eq);
    opt_masks(opt_eq, 256, patterns[0], m);
    plain_masks(plain_eq, 256, patterns[0], m);
    c_masks(c_eq, 256, patterns[0], m);
    measure("scan", m, n, pairs, reuse, COUNT(reuse));
}

// Independent bit-at-a-time CRC-32/ISO-HDLC, including both inversions.
static uint32_t bitwise(uint32_t seed, const uint8_t *s, unsigned n) {
    uint32_t c = ~seed;
    for (unsigned i = 0; i < n; ++i) {
        c ^= s[i];
        for (int j = 0; j < 8; ++j) c = (c >> 1) ^ ((c & 1) ? 0xedb88320u : 0);
    }
    return ~c;
}

static void crc_inputs(unsigned n) {
    unsigned count = n > sizeof data / pairs ? sizeof data / n : pairs;
    for (unsigned k = 0; k < count; ++k) {
        uint8_t *s = data + k * n;
        uint32_t seed = k ? random_word() : 0;
        for (unsigned i = 0; i < n; ++i) s[i] = random_word();
        inputs[k] = (Input){NULL, s, 0, n, seed, bitwise(seed, s, n)};
    }
    measure("crc32", 0, n, count, checksums, COUNT(checksums));
}

int main(int argc, char **argv) {
    quick = argc == 2 && !strcmp(argv[1], "--quick");
    if (argc != 1 + quick) return 2;
    fprintf(stderr, "zlib %s · %s\n", zlibVersion(), quick ? "quick smoke test" : "three rotations");
    puts("workload\tm\tn\tmethod\tsample\tslot\tcalls\telapsed_ns");
    // Empty text exposes initialization and mask construction alone.
    levenshtein(0, 0, 0);
    levenshtein(64, 0, 0);
    for (int same = 0; same <= 1; ++same) {
        levenshtein(8, 8, same);
        levenshtein(16, 32, same);
        levenshtein(64, 64, same);
        levenshtein(64, 512, same);
    }
    opt_crc_table(opt_tab, 256);
    plain_crc_table(plain_tab, 256);
    c_crc_table(c_tab, 256);
    crc_inputs(0);
    crc_inputs(64);
    crc_inputs(1024);
    crc_inputs(4096);
    crc_inputs(65536);
    if (fclose(stdout)) { perror("samples.tsv"); return 2; }
    return 0;
}
