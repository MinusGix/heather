/* Runs the compiled heap, counts its instructions, and times it next to malloc.
 *
 *   heather build heap_for_c.hthr --export empty_heap --obj empty_heap.o --header empty_heap.h
 *   heather build heap_for_c.hthr --export take --obj take.o --header take.h
 *   heather build heap_for_c.hthr --export give --obj give.o --header give.h
 *   gcc -O2 -o heap heap_for_c.c empty_heap.o take.o give.o && ./heap
 */
#include <signal.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <sys/ptrace.h>
#include <sys/user.h>
#include <sys/wait.h>
#include <time.h>
#include <unistd.h>
#include "empty_heap.h"
#include "take.h"
#include "give.h"

enum { COUNT = 32, WORDS = 512 * COUNT };
static uint64_t mem[WORDS + 1];

/* What was there before doesn't matter. */
static void new_heap(void) {
    memset(mem, 0x99, sizeof mem);
    empty_heap(mem, WORDS + 1, WORDS + 1);
}

static uint64_t get(uint64_t n) { take(mem, WORDS + 1, WORDS + 1, n); return mem[WORDS]; }
static void back(uint64_t b, uint64_t n) { give(mem, WORDS + 1, WORDS + 1, b, n); }

static uint64_t n = 3, block;
static void one_get(void) { get(n); }
static void one_back(void) { back(block, n); }
static void make(void) { empty_heap(mem, WORDS + 1, WORDS + 1); }
static void nothing(void) { }

/* The instructions of `f`, one step at a time. */
static long steps(void (*f)(void)) {
    pid_t p = fork();
    if (!p) { ptrace(PTRACE_TRACEME, 0, 0, 0); raise(SIGSTOP); __asm__("int3"); f(); __asm__("int3"); _exit(0); }
    int status;
    waitpid(p, &status, 0);
    ptrace(PTRACE_CONT, p, 0, 0);
    waitpid(p, &status, 0);
    long count = 0;
    for (;; count++) {
        struct user_regs_struct r;
        ptrace(PTRACE_GETREGS, p, 0, &r);
        if ((ptrace(PTRACE_PEEKTEXT, p, r.rip, 0) & 0xff) == 0xcc) break;
        ptrace(PTRACE_SINGLESTEP, p, 0, 0);
        waitpid(p, &status, 0);
    }
    kill(p, SIGKILL);
    waitpid(p, &status, 0);
    return count;
}

static double now(void) { struct timespec t; clock_gettime(CLOCK_MONOTONIC, &t); return t.tv_sec * 1e9 + t.tv_nsec; }
static void *hide(void *p) { __asm__ volatile("" : "+r"(p) : : "memory"); return p; }

int main(void) {
    new_heap();
    uint64_t a = get(3), b = get(3), c = get(4);
    back(b, 3);
    uint64_t d = get(3), e = get(513);
    int right = a == 512 && b == 515 && c == 1024 && d == 515 && e == 0;   /* `some_blocks_are` in examples.hthr */
    printf("the same blocks as in the checker: %s\n", right ? "yes" : "NO");

    long call = steps(nothing);
    memset(mem, 0x99, sizeof mem);
    printf("an empty heap of 32 pages: %ld instructions\n", steps(make) - call);
    const int tried[] = {3, 100, 512};
    for (int i = 0; i < 3; i++) {
        n = tried[i];
        new_heap();
        long first = steps(one_get) - call;
        get(n);
        long second = steps(one_get) - call;
        block = get(n);
        printf("%3lu words: %ld instructions for the first block, %ld for the second, %ld to give one back\n", n, first, second, steps(one_back) - call);
    }

    enum { N = 1000, R = 2000 };
    static uint64_t held[N];
    static void *other[N];
    new_heap();
    double t0 = now();
    for (int r = 0; r < R; r++) { for (int i = 0; i < N; i++) held[i] = get(3); for (int i = 0; i < N; i++) back(held[i], 3); }
    double t1 = now();
    for (int r = 0; r < R; r++) { for (int i = 0; i < N; i++) other[i] = hide(malloc(24)); for (int i = 0; i < N; i++) free(other[i]); }
    double t2 = now();
    printf("%d blocks of 24 bytes and back: %.1f ns for each, malloc and free %.1f ns\n", N, (t1 - t0) / N / R, (t2 - t1) / N / R);
    return !right;
}
