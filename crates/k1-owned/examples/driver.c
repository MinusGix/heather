#define _POSIX_C_SOURCE 200809L
#include <stdio.h>
#include <stdlib.h>
#include <time.h>
#include "owned.h"
#include "boxed.h"
PROTOTYPE;
static Slot slots[16384*64];
static uint64_t x[16384], input[16384], src[16384];
#define IS_KERNEL 1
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
    for (size_t i = 0; i < n; ++i) {
        src[i] = i + 1 < n;
#if IS_copy_slice
        input[i] = 0;
#else
        input[i] = src[i];
#endif
    }
    int paired = 0;
#if IS_dot_product || IS_axpy_inplace || IS_memcmp_u64
    paired = 1;
#endif
    double samples[3][5];
    for (int round = 0; round < 5; ++round) {
      for (int k = 0; k < 3; ++k) {
        int mode = (k + round) % 3;
        if (!mode && paired && n > 64) continue;
        size_t reps = (mode ? 33554432 : paired ? 4096 : 262144) / n;
        for (size_t i = 0; i < n; ++i) x[i] = input[i];
        double start = 0;
        for (size_t j = 0; j <= reps; ++j) {
            if (j == 1) start = now();
            Arena a = {slots, sizeof slots / sizeof *slots, OK};
            uint64_t y = mode == 0 ? boxed_KERNEL(&a,PREFIX input,n EXTRA OUTPUT) :
                         mode == 1 ? owned_KERNEL(PREFIX x,n EXTRA) : hand(PREFIX x,n EXTRA);
            if (a.fault || y != expected) return 2;
        }
        samples[mode][round] = (now() - start) / reps;
        size_t calls = mode ? reps + 1 : 1;
        for (size_t i = 0; i < n; ++i) {
            uint64_t want = input[i];
#if IS_axpy_inplace
            want += calls * src[i];
#elif IS_zero_u64
            want = 0;
#elif IS_floor_inplace || IS_fill_u64 || IS_clamp_inplace
            want = 1;
#elif IS_add_inplace
            want += calls;
#elif IS_copy_slice
            want = src[i];
#elif IS_reverse_inplace
            if (calls % 2) want = input[n-1-i];
#endif
            if (x[i] != want || src[i] != (i+1<n)) return 3;
        }
      }
    }
    for (int mode = 0; mode < 3; ++mode) {
        if (!mode && paired && n > 64) { printf("boxed skipped - "); continue; }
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
