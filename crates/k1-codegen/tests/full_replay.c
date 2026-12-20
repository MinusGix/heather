/* Linux x86-64. Exit 0/1 for a verdict, >= 2 for a harness or heap fault. */
#include "checker.h"
#include <sys/resource.h>
static uint8_t bytes[256 * 1024];
static K1Cell heap[1 << 23];

static int check(size_t n, K1Stats *stats) {
    if (n == sizeof bytes) return 2;
    int fault = k1_bytes(bytes, n, heap, sizeof heap / sizeof *heap, stats);
    if (fault) return 2 + fault;
    return stats->result > 1 ? 2 : !stats->result;
}

#ifdef STANDALONE
int run(void) {
    size_t n = 0;
    while (n < sizeof bytes) {
        long got;
        __asm__ volatile("syscall" : "=a"(got)
            : "a"(0), "D"(0), "S"(bytes+n), "d"(sizeof bytes-n)
            : "rcx", "r11", "memory");
        if (got < 0) return 2;
        if (!got) break;
        n += (size_t)got;
    }
    struct { K1Stats stats; long rss; } report = {0};
    int status = check(n, &report.stats);
    struct rusage usage;
    long rc;
    __asm__ volatile("syscall" : "=a"(rc) : "a"(98), "D"(RUSAGE_SELF), "S"(&usage)
        : "rcx", "r11", "memory");
    if (rc) return 2;
    report.rss = usage.ru_maxrss;
    __asm__ volatile("syscall" : "=a"(rc) : "a"(1), "D"(1), "S"(&report), "d"(sizeof report)
        : "rcx", "r11", "memory");
    return rc == sizeof report ? status : 2;
}
__asm__(".text\n.globl _start\n_start:\n"
        "call run\nmov %eax,%edi\nmov $60,%eax\nsyscall\n");
#else
#include <stdio.h>
int main(void) {
    K1Stats stats;
    size_t n = fread(bytes, 1, sizeof bytes, stdin);
    if (ferror(stdin)) return 2;
    /* Exhaust during reduction, then reuse the same buffer from scratch. */
    if (k1_bytes(bytes, n, heap, 8 * n + 1024, &stats) != 1) return 2;
    return check(n, &stats);
}
#endif
