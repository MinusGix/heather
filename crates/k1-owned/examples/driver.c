#define _POSIX_C_SOURCE 200809L
#include <stdio.h>
#include <stdlib.h>
#include <time.h>
#include "owned.h"
#include "boxed.h"
PROTOTYPE;
static Slot slots[16384*16];
static uint64_t x[16384];
static double now(void) {
    struct timespec t;
    if (clock_gettime(CLOCK_MONOTONIC, &t)) abort();
    return t.tv_sec * 1e9 + t.tv_nsec;
}
int main(int argc, char **argv) {
    if (argc != 3) return 1;
    size_t n = strtoul(argv[1], NULL, 10);
    uint64_t expected = strtoull(argv[2], NULL, 10);
    if (!n || n > 16384) return 1;
    for (size_t i = 0; i + 1 < n; ++i) x[i] = 1;
    double samples[3][5];
    for (int round = 0; round < 5; ++round) {
      for (int k = 0; k < 3; ++k) {
        int mode = (k + round) % 3;
        size_t reps = (mode ? 33554432 : 262144) / n;
        double start = 0;
        for (size_t j = 0; j <= reps; ++j) {
            if (j == 1) start = now();
            Arena a = {slots, sizeof slots / sizeof *slots, OK};
            uint64_t y = mode == 0 ? boxed_KERNEL(&a,x,n SEED) :
                         mode == 1 ? owned_KERNEL(x,n SEED) : hand(x,n SEED);
            if (a.fault || y != expected) return 2;
        }
        samples[mode][round] = (now() - start) / reps;
      }
    }
    for (int mode = 0; mode < 3; ++mode) {
        double *s = samples[mode];
        for (int i = 1; i < 5; ++i) {
            for (int j = i; j && s[j] < s[j-1]; --j) {
                double v = s[j];
                s[j] = s[j-1];
                s[j-1] = v;
            }
        }
        double ns = s[2];
        printf("%s %.2f %.5f ", mode == 0 ? "boxed" : mode == 1 ? "owned" : "hand", ns, 8*n/ns);
    }
    puts("");
}
