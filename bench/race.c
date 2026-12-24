/* Runs one version of one program. scripts/race calls it:
 *
 *   race check          one number for the answers at many sizes
 *   race time MS        for each size: items, and ticks for the runs of MS milliseconds
 *   race count N        how often each instruction ran at size N
 */
#define _GNU_SOURCE
#include "race.h"
#include <signal.h>
#include <stdio.h>
#include <stdlib.h>
#include <sys/mman.h>
#include <time.h>
#include <ucontext.h>
#include <x86intrin.h>

static uint64_t seed;
uint64_t next(void) { seed ^= seed << 13; seed ^= seed >> 7; seed ^= seed << 17; return seed * 0x2545f4914f6cdd1d; }

uint64_t digest(const void *bytes, size_t n) {
    const uint8_t *p = bytes;
    uint64_t h = 0xcbf29ce484222325;
    for (size_t i = 0; i < n; i++) h = (h ^ p[i]) * 0x100000001b3;
    return h;
}

static struct { char *at; size_t size; } rooms[16];
static int used;
void *room(size_t bytes) {
    size_t size = (bytes + 4095) / 4096 * 4096;
    char *p = mmap(NULL, size + 4096, PROT_READ | PROT_WRITE, MAP_PRIVATE | MAP_ANONYMOUS, -1, 0);
    if (p == MAP_FAILED || used == 16 || mprotect(p + size, 4096, PROT_NONE)) { perror("room"); exit(1); }
    memset(p, 1, size);
    rooms[used].at = p;
    rooms[used++].size = size + 4096;
    return p + size - bytes;
}

static void start(size_t n) {
    while (used) { used--; munmap(rooms[used].at, rooms[used].size); }
    seed = 88172645463325252u + n;
    prepare(n);
    reset();
}

static uint64_t ticks(void) { unsigned aux; _mm_lfence(); uint64_t t = __rdtscp(&aux); _mm_lfence(); return t; }

/* Ticks for a chain of 4096 additions, each of which waits for the one before,
 * so 4096 cycles. The clock of the processor changes, and the ticks don't. */
static uint64_t chain(void) {
    uint64_t best = UINT64_MAX;
    for (int i = 0; i < 12; i++) {
        uint64_t x = 0, y = 3, n = 256, t = ticks();
        __asm__ volatile("1: .rept 16; add %2, %0; .endr; dec %1; jnz 1b" : "+r"(x), "+r"(n) : "r"(y));
        t = ticks() - t;
        if (t < best) best = t;
    }
    return best;
}

static int order(const void *a, const void *b) { uint64_t x = *(const uint64_t *)a, y = *(const uint64_t *)b; return (x > y) - (x < y); }

static void timed(double ms) {
    enum { MOST = 20000 };
    static uint64_t took[MOST];
    for (int s = 0; s < 3; s++) {
        if (!sizes[s]) continue;
        start(sizes[s]);
        run();
        uint64_t before = chain(), begin = ticks(), limit = (uint64_t)(ms * 1e-3 * 2.1e9);
        int n = 0;
        while (n < MOST && (n < 2 || ticks() - begin < limit)) {
            reset();
            uint64_t t = ticks();
            run();
            took[n++] = ticks() - t;
        }
        uint64_t after = chain();
        qsort(took, n, sizeof *took, order);
        printf("size %zu items %zu runs %d least %lu half %lu chain %lu %lu\n", sizes[s], items(), n, took[0], took[n / 2], before, after);
    }
}

/* With this flag, the processor stops after each instruction. */
extern char __executable_start, etext;
static uint32_t *times;
static uint64_t elsewhere;
static void stopped(int sig, siginfo_t *info, void *context) {
    (void)sig; (void)info;
    char *at = (char *)((ucontext_t *)context)->uc_mcontext.gregs[REG_RIP];
    if (at >= &__executable_start && at < &etext) times[at - &__executable_start]++; else elsewhere++;
}
static void count(size_t n) {
    start(n);
    times = calloc(&etext - &__executable_start, sizeof *times);
    struct sigaction act = {.sa_sigaction = stopped, .sa_flags = SA_SIGINFO};
    sigaction(SIGTRAP, &act, NULL);
    __writeeflags(__readeflags() | 0x100);
    run();
    __writeeflags(__readeflags() & ~0x100ull);
    printf("items %zu elsewhere %lu\n", items(), elsewhere);
    for (char *p = &__executable_start; p < &etext; p++) if (times[p - &__executable_start]) printf("%lx %u\n", (unsigned long)p, times[p - &__executable_start]);
}

static void check(void) {
    uint64_t all = 0;
    for (size_t n = 0; n < 130; n = n < 40 ? n + 1 : n + 13) { start(n); run(); all = all * 31 + answer(); }
    for (int s = 0; s < 2; s++) if (sizes[s]) { start(sizes[s]); run(); reset(); run(); all = all * 31 + answer(); }
    printf("answers %016lx\n", all);
}

int main(int argc, char **argv) {
    if (argc == 2 && !strcmp(argv[1], "check")) check();
    else if (argc == 3 && !strcmp(argv[1], "time")) timed(atof(argv[2]));
    else if (argc == 3 && !strcmp(argv[1], "count")) count(strtoul(argv[2], NULL, 10));
    else return 2;
    return 0;
}
