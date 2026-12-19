#pragma once
#include <algorithm>
#include <array>
#include <chrono>
#include <cstdio>
#include <cstdlib>
#include <string>

using Clock = std::chrono::steady_clock;

static void header() {
    std::puts("test,engine,bytes,median_ns,second_low_ns,second_high_ns,MBps");
}

static void check(bool ok, const char *test, size_t n) {
    if (!ok) {
        std::fprintf(stderr, "answer mismatch in %s, %zu bytes\n", test, n);
        std::exit(1);
    }
}

template<class F>
static void measure(const std::string &test, const char *engine, size_t n, F op, bool throughput = true) {
    auto batch = [&](int count) {
        auto start = Clock::now();
        for (int i = 0; i < count; ++i) {
            // Consume the answer and prevent loop-invariant input hoisting.
            asm volatile("" : : "r"(op()) : "memory");
        }
        return std::chrono::duration<double, std::nano>(Clock::now() - start).count();
    };
    int count = 1;
    while (count < (1 << 23) && batch(count) < 3e6) count *= 2;
    std::array<double, 9> times;
    for (double &ns : times) ns = batch(count) / count;
    std::sort(times.begin(), times.end());
    std::printf("%s,%s,%zu,%.3f,%.3f,%.3f,", test.c_str(), engine, n,
                times[4], times[1], times[7]);
    if (throughput)
        std::printf("%.2f", 1000.0 * n / times[4]);
    std::puts("");
}
