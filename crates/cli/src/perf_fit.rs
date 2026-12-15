//! `heather obj fit` (`heather perf-fit`):
//! Noise-resistant empirical x86-64 microarchitecture calibrator
//! (docs/native/performance-models-design.md §4).
//!
//! Combines published LLVM scheduling priors (`profiles/llvm/*.json`) with
//! controlled, differential microbenchmark probes measured via Linux
//! `perf_event_open` user-mode core cycle counters (`PERF_COUNT_HW_CPU_CYCLES`
//! + `PERF_COUNT_HW_BRANCH_MISSES`, works unprivileged at
//! `perf_event_paranoid <= 2`), falling back to AMD `RDPRU` (`APERF`) and
//! `RDTSCP` where counters are restricted.
//!
//! Because OS/SMT/background noise is one-sided (it adds cycles rather than
//! accelerating silicon), each probe executes multiple short bursts and fits
//! the 5th-percentile (`p5`) physical floor while reporting the median (`p50`)
//! and interquartile range (`IQR = p75 - p25`) honestly.

use std::collections::BTreeMap;
use std::fmt::Write as _;
use std::path::PathBuf;
use std::process::{Command, ExitCode};

use crate::color;
use crate::perf_obj::CoreProfile;

const USAGE: &str = "usage: heather obj fit [--cpu <name>] [--profile-file <base.json>] [--out <calibrated.json>] [--bursts <n>] [--quick] [--json]";

/// Self-contained C99 + inline x86-64 probe binary (MIT OR Apache-2.0, zero
/// `unsafe` Rust in the workspace). Compiled on demand with `gcc`/`cc`.
const PROBE_C_SRC: &str = r#"
#define _GNU_SOURCE
#include <errno.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <sys/ioctl.h>
#include <sys/mman.h>
#include <sys/syscall.h>
#include <unistd.h>
#include <linux/perf_event.h>

static int perf_open(uint32_t type, uint64_t config) {
    struct perf_event_attr pe;
    memset(&pe, 0, sizeof(pe));
    pe.type = type;
    pe.size = sizeof(pe);
    pe.config = config;
    pe.disabled = 1;
    pe.exclude_kernel = 1;
    pe.exclude_hv = 1;
    long fd = syscall(SYS_perf_event_open, &pe, 0, -1, -1, 0);
    return fd < 0 ? -1 : (int)fd;
}

static int g_fd_cyc = -1;
static int g_fd_brmiss = -1;
static int g_use_rdpru = 0;

static int cpu_has_rdpru(void) {
    uint32_t eax, ebx, ecx, edx;
    __asm__ volatile("cpuid" : "=a"(eax), "=b"(ebx), "=c"(ecx), "=d"(edx) : "a"(0x80000000U));
    if (eax < 0x80000008U) return 0;
    __asm__ volatile("cpuid" : "=a"(eax), "=b"(ebx), "=c"(ecx), "=d"(edx) : "a"(0x80000008U));
    return (ebx & (1U << 4)) != 0;
}

static inline uint64_t read_rdpru_aperf(void) {
    uint32_t lo, hi;
    __asm__ volatile("lfence\n\t.byte 0x0f, 0x01, 0xfd" : "=a"(lo), "=d"(hi) : "c"(1U) : "memory");
    return ((uint64_t)hi << 32) | lo;
}

static inline uint64_t read_rdtscp(void) {
    uint32_t lo, hi, aux;
    __asm__ volatile("lfence\n\trdtscp" : "=a"(lo), "=d"(hi), "=c"(aux) :: "memory");
    return ((uint64_t)hi << 32) | lo;
}

static uint64_t t0_cyc = 0;

static inline void timer_start(void) {
    if (g_fd_cyc >= 0) {
        ioctl(g_fd_cyc, PERF_EVENT_IOC_RESET, 0);
        if (g_fd_brmiss >= 0) ioctl(g_fd_brmiss, PERF_EVENT_IOC_RESET, 0);
        ioctl(g_fd_cyc, PERF_EVENT_IOC_ENABLE, 0);
        if (g_fd_brmiss >= 0) ioctl(g_fd_brmiss, PERF_EVENT_IOC_ENABLE, 0);
    } else if (g_use_rdpru) {
        t0_cyc = read_rdpru_aperf();
    } else {
        t0_cyc = read_rdtscp();
    }
}

static inline uint64_t timer_stop(uint64_t *brmiss_out) {
    if (g_fd_cyc >= 0) {
        ioctl(g_fd_cyc, PERF_EVENT_IOC_DISABLE, 0);
        if (g_fd_brmiss >= 0) ioctl(g_fd_brmiss, PERF_EVENT_IOC_DISABLE, 0);
        uint64_t cyc = 0, bm = 0;
        if (read(g_fd_cyc, &cyc, sizeof(cyc)) != sizeof(cyc)) cyc = 0;
        if (g_fd_brmiss >= 0 && read(g_fd_brmiss, &bm, sizeof(bm)) != sizeof(bm)) bm = 0;
        if (brmiss_out) *brmiss_out = bm;
        return cyc;
    } else if (g_use_rdpru) {
        uint64_t t1 = read_rdpru_aperf();
        if (brmiss_out) *brmiss_out = 0;
        return t1 - t0_cyc;
    } else {
        uint64_t t1 = read_rdtscp();
        if (brmiss_out) *brmiss_out = 0;
        return t1 - t0_cyc;
    }
}

static int cmp_double(const void *a, const void *b) {
    double da = *(const double *)a;
    double db = *(const double *)b;
    return (da > db) - (da < db);
}

static double quantile(const double *sorted, int n, double q) {
    if (n <= 0) return 0.0;
    double idx = q * (double)(n - 1);
    int lo = (int)idx;
    int hi = lo + 1 < n ? lo + 1 : lo;
    double frac = idx - (double)lo;
    return sorted[lo] * (1.0 - frac) + sorted[hi] * frac;
}

static void report_probe(const char *name, double *samples, int n) {
    qsort(samples, (size_t)n, sizeof(double), cmp_double);
    double p5 = quantile(samples, n, 0.05);
    double p10 = quantile(samples, n, 0.10);
    double p25 = quantile(samples, n, 0.25);
    double p50 = quantile(samples, n, 0.50);
    double p75 = quantile(samples, n, 0.75);
    double iqr = p75 - p25;
    printf("PROBE %s %.4f %.4f %.4f %.4f\n", name, p5, p10, p50, iqr);
}

static volatile uint64_t g_sink = 0;

#define REP4(X)  X X X X
#define REP16(X) REP4(X) REP4(X) REP4(X) REP4(X)
#define REP32(X) REP16(X) REP16(X)

static double run_alu(uint64_t iters) {
    uint64_t x = 1, c = 1;
    timer_start();
    for (uint64_t i = 0; i < iters; i++) {
        __asm__ volatile(REP32("addq %[c], %[x]\n\t") : [x] "+r"(x) : [c] "r"(c) : "cc");
    }
    uint64_t cyc = timer_stop(NULL);
    g_sink ^= x;
    return (double)cyc / (double)(iters * 32ULL);
}

static double run_mul(uint64_t iters) {
    uint64_t x = 3, c = 5;
    timer_start();
    for (uint64_t i = 0; i < iters; i++) {
        __asm__ volatile(REP32("imulq %[c], %[x]\n\t") : [x] "+r"(x) : [c] "r"(c) : "cc");
    }
    uint64_t cyc = timer_stop(NULL);
    g_sink ^= x;
    return (double)cyc / (double)(iters * 32ULL);
}

static double run_lea_simple(uint64_t iters) {
    uint64_t x = 1;
    timer_start();
    for (uint64_t i = 0; i < iters; i++) {
        __asm__ volatile(REP32("leaq 1(%[x]), %[x]\n\t") : [x] "+r"(x));
    }
    uint64_t cyc = timer_stop(NULL);
    g_sink ^= x;
    return (double)cyc / (double)(iters * 32ULL);
}

static double run_lea_complex(uint64_t iters) {
    uint64_t x = 1;
    timer_start();
    for (uint64_t i = 0; i < iters; i++) {
        __asm__ volatile(REP32("leaq 7(%[x], %[x], 2), %[x]\n\t") : [x] "+r"(x));
    }
    uint64_t cyc = timer_stop(NULL);
    g_sink ^= x;
    return (double)cyc / (double)(iters * 32ULL);
}

static double run_shift(uint64_t iters) {
    uint64_t x = 0x123456789abcdef1ULL;
    timer_start();
    for (uint64_t i = 0; i < iters; i++) {
        __asm__ volatile(REP32("rorq $1, %[x]\n\t") : [x] "+r"(x) :: "cc");
    }
    uint64_t cyc = timer_stop(NULL);
    g_sink ^= x;
    return (double)cyc / (double)(iters * 32ULL);
}

static double run_popcnt(uint64_t iters) {
    uint64_t x = 1;
    timer_start();
    for (uint64_t i = 0; i < iters; i++) {
        __asm__ volatile(REP32("popcntq %[x], %[x]\n\t") : [x] "+r"(x) :: "cc");
    }
    uint64_t cyc = timer_stop(NULL);
    g_sink ^= x;
    return (double)cyc / (double)(iters * 32ULL);
}

static double run_tzcnt(uint64_t iters) {
    uint64_t x = 1;
    timer_start();
    for (uint64_t i = 0; i < iters; i++) {
        /* 4-cycle pure chain: 1 -> 0 -> 64 -> 6 -> 1 */
        __asm__ volatile(REP32("tzcntq %[x], %[x]\n\t") : [x] "+r"(x) :: "cc");
    }
    uint64_t cyc = timer_stop(NULL);
    g_sink ^= x;
    return (double)cyc / (double)(iters * 32ULL);
}

static double run_lzcnt(uint64_t iters) {
    uint64_t x = 58;
    timer_start();
    for (uint64_t i = 0; i < iters; i++) {
        /* Fixed point: lzcnt64(58) == 58 */
        __asm__ volatile(REP32("lzcntq %[x], %[x]\n\t") : [x] "+r"(x) :: "cc");
    }
    uint64_t cyc = timer_stop(NULL);
    g_sink ^= x;
    return (double)cyc / (double)(iters * 32ULL);
}

static double run_bswap(uint64_t iters) {
    uint64_t x = 0x0123456789abcdefULL;
    timer_start();
    for (uint64_t i = 0; i < iters; i++) {
        __asm__ volatile(REP32("bswapq %[x]\n\t") : [x] "+r"(x));
    }
    uint64_t cyc = timer_stop(NULL);
    g_sink ^= x;
    return (double)cyc / (double)(iters * 32ULL);
}

static double run_cmov(uint64_t iters) {
    uint64_t x = 1, y = 2, nz = 1;
    timer_start();
    __asm__ volatile("testq %[nz], %[nz]\n\t" :: [nz] "r"(nz) : "cc");
    for (uint64_t i = 0; i < iters; i++) {
        __asm__ volatile(
            "testq %[nz], %[nz]\n\t"
            REP16("cmovneq %[x], %[y]\n\tcmovneq %[y], %[x]\n\t")
            : [x] "+r"(x), [y] "+r"(y)
            : [nz] "r"(nz)
            : "cc"
        );
    }
    uint64_t cyc = timer_stop(NULL);
    g_sink ^= x ^ y;
    return (double)cyc / (double)(iters * 32ULL);
}

static double run_div64(uint64_t iters) {
    uint64_t a = 0x123456789abcdef1ULL;
    uint64_t d = 7;
    uint64_t base = 0x1000000000000000ULL;
    timer_start();
    for (uint64_t i = 0; i < iters; i++) {
        __asm__ volatile(
            REP4("xorl %%edx, %%edx\n\torq %[base], %%rax\n\tdivq %[d]\n\t")
            : "+a"(a)
            : [d] "r"(d), [base] "r"(base)
            : "rdx", "cc"
        );
    }
    uint64_t cyc = timer_stop(NULL);
    g_sink ^= a;
    /* Subtract ~1 cycle for the dependent `orq` in each step */
    double raw = (double)cyc / (double)(iters * 4ULL);
    return raw > 1.0 ? raw - 1.0 : raw;
}

static double run_stlf(uint64_t iters) {
    /* 32 distinct 8-byte slots defeat small PC-indexed PSF / memory-renaming
       tables (e.g. Zen 3's ~16-entry PSF) so we measure true execution-stage
       store-to-load forwarding latency across the L1D store queue. */
    uint64_t buf[32] __attribute__((aligned(64)));
    memset(buf, 0, sizeof(buf));
    uint64_t x = 1;
    #define STLF_PAIR(OFF) "movq %[x], " #OFF "(%[p])\n\tmovq " #OFF "(%[p]), %[x]\n\t"
    timer_start();
    for (uint64_t i = 0; i < iters; i++) {
        __asm__ volatile(
            STLF_PAIR(0)   STLF_PAIR(8)   STLF_PAIR(16)  STLF_PAIR(24)
            STLF_PAIR(32)  STLF_PAIR(40)  STLF_PAIR(48)  STLF_PAIR(56)
            STLF_PAIR(64)  STLF_PAIR(72)  STLF_PAIR(80)  STLF_PAIR(88)
            STLF_PAIR(96)  STLF_PAIR(104) STLF_PAIR(112) STLF_PAIR(120)
            STLF_PAIR(128) STLF_PAIR(136) STLF_PAIR(144) STLF_PAIR(152)
            STLF_PAIR(160) STLF_PAIR(168) STLF_PAIR(176) STLF_PAIR(184)
            STLF_PAIR(192) STLF_PAIR(200) STLF_PAIR(208) STLF_PAIR(216)
            STLF_PAIR(224) STLF_PAIR(232) STLF_PAIR(240) STLF_PAIR(248)
            : [x] "+r"(x)
            : [p] "r"(buf)
            : "memory"
        );
    }
    #undef STLF_PAIR
    uint64_t cyc = timer_stop(NULL);
    g_sink ^= x ^ buf[0];
    return (double)cyc / (double)(iters * 32ULL);
}

/* Random single-cycle Sattolo permutation pointer chase across cache-line nodes */
static void *make_chase_ring(size_t bytes) {
    size_t nodes = bytes / 64;
    if (nodes < 4) nodes = 4;
    size_t total = nodes * 64;
    size_t align = total >= (2ULL * 1024 * 1024) ? (2ULL * 1024 * 1024) : 64;
    void *raw = NULL;
    if (posix_memalign(&raw, align, total) != 0 || !raw) return NULL;
#ifdef MADV_HUGEPAGE
    if (total >= (2ULL * 1024 * 1024)) {
        (void)madvise(raw, total, MADV_HUGEPAGE);
    }
#endif
    memset(raw, 0, total);
    size_t *perm = (size_t *)malloc(nodes * sizeof(size_t));
    if (!perm) { free(raw); return NULL; }
    for (size_t i = 0; i < nodes; i++) perm[i] = i;
    uint64_t rng = 0x9e3779b97f4a7c15ULL ^ (uint64_t)bytes;
    for (size_t i = nodes - 1; i > 0; i--) {
        rng ^= rng << 13; rng ^= rng >> 7; rng ^= rng << 17;
        size_t j = (size_t)(rng % i); /* Sattolo: strictly < i -> single cycle */
        size_t tmp = perm[i]; perm[i] = perm[j]; perm[j] = tmp;
    }
    uint8_t *base = (uint8_t *)raw;
    for (size_t i = 0; i < nodes; i++) {
        void **slot = (void **)(base + i * 64);
        *slot = (void *)(base + perm[i] * 64);
    }
    free(perm);
    return raw;
}

static double run_chase(void **cursor, uint64_t iters) {
    void *p = *cursor;
    timer_start();
    for (uint64_t i = 0; i < iters; i++) {
        __asm__ volatile(REP16("movq (%[p]), %[p]\n\t") : [p] "+r"(p) :: "memory");
    }
    uint64_t cyc = timer_stop(NULL);
    *cursor = p;
    g_sink ^= (uint64_t)(uintptr_t)p;
    return (double)cyc / (double)(iters * 16ULL);
}

/* Pure in-register xorshift64 paired branch loop: zero memory/cache traffic,
   and an aperiodic 2^64-1 bit stream so modern TAGE predictors cannot memorize it. */
__attribute__((noinline))
static uint64_t run_branch_xorshift(uint64_t seed, uint64_t mask, size_t n, uint64_t *brmiss_out) {
    uint64_t r = seed;
    uint64_t acc = 0;
    __asm__ volatile("" : "+r"(mask));
    timer_start();
    for (size_t i = 0; i < n; i++) {
        r ^= r << 13;
        r ^= r >> 7;
        r ^= r << 17;
        uint64_t bit = r & mask;
        __asm__ volatile(
            "testq %[bit], %[bit]\n\t"
            "jz 1f\n\t"
            "addq $1, %[acc]\n\t"
            "1:\n\t"
            : [acc] "+r"(acc)
            : [bit] "r"(bit)
            : "cc"
        );
    }
    uint64_t cyc = timer_stop(brmiss_out);
    g_sink ^= acc ^ r;
    return cyc;
}

int main(int argc, char **argv) {
    int bursts = 40;
    int quick = 0;
    for (int i = 1; i < argc; i++) {
        if (strcmp(argv[i], "--bursts") == 0 && i + 1 < argc) {
            bursts = atoi(argv[++i]);
            if (bursts < 5) bursts = 5;
            if (bursts > 200) bursts = 200;
        } else if (strcmp(argv[i], "--quick") == 0) {
            quick = 1;
        }
    }

    g_fd_cyc = perf_open(PERF_TYPE_HARDWARE, PERF_COUNT_HW_CPU_CYCLES);
    if (g_fd_cyc >= 0) {
        g_fd_brmiss = perf_open(PERF_TYPE_HARDWARE, PERF_COUNT_HW_BRANCH_MISSES);
        printf("COUNTER perf_event_open(hw_cpu_cycles%s)\n",
               g_fd_brmiss >= 0 ? "+hw_branch_misses" : "");
    } else if (cpu_has_rdpru()) {
        g_use_rdpru = 1;
        printf("COUNTER rdpru(aperf)\n");
    } else {
        printf("COUNTER rdtscp(nominal)\n");
    }

    double *s = (double *)malloc((size_t)bursts * sizeof(double));
    uint64_t chain_it = quick ? 400 : 1600;
    uint64_t div_it = quick ? 200 : 800;

    /* Warmup */
    run_alu(500);

    for (int b = 0; b < bursts; b++) s[b] = run_alu(chain_it);
    report_probe("alu_lat", s, bursts);

    for (int b = 0; b < bursts; b++) s[b] = run_mul(chain_it);
    report_probe("mul_lat", s, bursts);

    for (int b = 0; b < bursts; b++) s[b] = run_lea_simple(chain_it);
    report_probe("lea_simple_lat", s, bursts);

    for (int b = 0; b < bursts; b++) s[b] = run_lea_complex(chain_it);
    report_probe("lea_complex_lat", s, bursts);

    for (int b = 0; b < bursts; b++) s[b] = run_shift(chain_it);
    report_probe("shift_lat", s, bursts);

    if (__builtin_cpu_supports("popcnt")) {
        for (int b = 0; b < bursts; b++) s[b] = run_popcnt(chain_it);
        report_probe("popcnt_lat", s, bursts);
    }
    if (__builtin_cpu_supports("bmi")) {
        for (int b = 0; b < bursts; b++) s[b] = run_tzcnt(chain_it);
        report_probe("tzcnt_lat", s, bursts);
    }
    if (__builtin_cpu_supports("abm") || __builtin_cpu_supports("bmi")) {
        for (int b = 0; b < bursts; b++) s[b] = run_lzcnt(chain_it);
        report_probe("lzcnt_lat", s, bursts);
    }

    for (int b = 0; b < bursts; b++) s[b] = run_bswap(chain_it);
    report_probe("bswap_lat", s, bursts);

    for (int b = 0; b < bursts; b++) s[b] = run_cmov(chain_it);
    report_probe("cmov_lat", s, bursts);

    for (int b = 0; b < bursts; b++) s[b] = run_div64(div_it);
    report_probe("div_lat", s, bursts);

    for (int b = 0; b < bursts; b++) s[b] = run_stlf(div_it);
    report_probe("stlf_fast_lat", s, bursts);

    /* Pointer-chasing memory hierarchy: L1 (16 KiB), L2 (256 KiB), L3 (4 MiB), DRAM (128 MiB).
       Advancing `cursor` continuously across bursts prevents DRAM bursts from re-reading L3. */
    struct { const char *name; size_t bytes; uint64_t warmup; uint64_t iters; } mem_probes[] = {
        { "load_l1_lat", 16ULL * 1024,          64,                quick ? 800 : 3200 },
        { "load_l2_lat", 256ULL * 1024,         512,               quick ? 500 : 2000 },
        { "load_l3_lat", 4ULL * 1024 * 1024,    quick ? 1024 : 4096, quick ? 250 : 1000 },
        { "dram_lat",    (quick ? 64ULL : 128ULL) * 1024 * 1024, 0, quick ? 150 : 500  },
    };
    for (int m = 0; m < 4; m++) {
        void *ring = make_chase_ring(mem_probes[m].bytes);
        if (!ring) continue;
        void *cursor = ring;
        if (mem_probes[m].warmup > 0) run_chase(&cursor, mem_probes[m].warmup);
        for (int b = 0; b < bursts; b++) s[b] = run_chase(&cursor, mem_probes[m].iters);
        report_probe(mem_probes[m].name, s, bursts);
        free(ring);
    }

    /* Paired differential in-register xorshift branch-mispredict penalty probe */
    const size_t BN = quick ? 8192 : 32768;
    run_branch_xorshift(0x123456789abcdef1ULL, 0ULL, 2048, NULL);
    run_branch_xorshift(0x123456789abcdef1ULL, 1ULL, 2048, NULL);
    for (int b = 0; b < bursts; b++) {
        uint64_t seed = 0x9e3779b97f4a7c15ULL ^ ((uint64_t)(b + 1) * 0xbf58476d1ce4e5b9ULL);
        uint64_t bm_pred = 0, bm_rand = 0;
        uint64_t c_pred = run_branch_xorshift(seed, 0ULL, BN, &bm_pred);
        uint64_t c_rand = run_branch_xorshift(seed, 1ULL, BN, &bm_rand);
        double dcyc = c_rand > c_pred ? (double)(c_rand - c_pred) : 0.0;
        double dmiss = (g_fd_brmiss >= 0 && bm_rand > bm_pred + 100)
            ? (double)(bm_rand - bm_pred)
            : (double)(BN / 2);
        s[b] = dcyc / dmiss;
    }
    report_probe("branch_mispredict_cost", s, bursts);

    free(s);
    if (g_fd_cyc >= 0) close(g_fd_cyc);
    if (g_fd_brmiss >= 0) close(g_fd_brmiss);
    return 0;
}
"#;

#[derive(Clone, Debug)]
struct ProbeStat {
    p5: f64,
    p10: f64,
    p50: f64,
    iqr: f64,
}

fn host_cpu_model() -> String {
    let Ok(txt) = std::fs::read_to_string("/proc/cpuinfo") else {
        return "unknown-x86_64".into();
    };
    for line in txt.lines() {
        if let Some(rest) = line.strip_prefix("model name")
            && let Some((_, val)) = rest.split_once(':')
        {
            return val.trim().to_string();
        }
    }
    "unknown-x86_64".into()
}

fn json_escape(s: &str) -> String {
    s.replace('\\', "\\\\").replace('"', "\\\"")
}

fn format_profile_json(
    p: &CoreProfile,
    base_name: &str,
    cpu_model: &str,
    counter_mode: &str,
    bursts: u64,
    stats: &BTreeMap<String, ProbeStat>,
) -> String {
    let mut out = String::new();
    out.push_str("{\n");
    out.push_str(&format!("  \"name\": \"{}\",\n", json_escape(&p.name)));
    out.push_str(&format!("  \"base_profile\": \"{}\",\n", json_escape(base_name)));
    out.push_str(&format!("  \"host_cpu\": \"{}\",\n", json_escape(cpu_model)));
    out.push_str(&format!("  \"counter\": \"{}\",\n", json_escape(counter_mode)));
    out.push_str(&format!("  \"bursts\": {bursts},\n"));
    out.push_str(&format!("  \"issue_width\": {},\n", p.issue_width));
    out.push_str(&format!("  \"rob_size\": {},\n", p.rob_size));
    out.push_str(&format!("  \"alu_pipes\": {},\n", p.alu_pipes));
    out.push_str(&format!("  \"agu_load_pipes\": {},\n", p.agu_load_pipes));
    out.push_str(&format!("  \"store_pipes\": {},\n", p.store_pipes));
    out.push_str(&format!("  \"branch_pipes\": {},\n", p.branch_pipes));
    out.push_str(&format!("  \"mul_pipes\": {},\n", p.mul_pipes));
    out.push_str(&format!("  \"fetch_window_bytes\": {},\n", p.fetch_window_bytes));
    out.push_str(&format!("  \"alu_lat\": {},\n", p.alu_lat));
    out.push_str(&format!("  \"lea_simple_lat\": {},\n", p.lea_simple_lat));
    out.push_str(&format!("  \"lea_complex_lat\": {},\n", p.lea_complex_lat));
    out.push_str(&format!("  \"shift_lat\": {},\n", p.shift_lat));
    out.push_str(&format!("  \"shift_cl_lat\": {},\n", p.shift_cl_lat));
    out.push_str(&format!("  \"mul_lat\": {},\n", p.mul_lat));
    out.push_str(&format!("  \"div_lat\": {},\n", p.div_lat));
    out.push_str(&format!("  \"popcnt_lat\": {},\n", p.popcnt_lat));
    out.push_str(&format!("  \"tzcnt_lat\": {},\n", p.tzcnt_lat));
    out.push_str(&format!("  \"lzcnt_lat\": {},\n", p.lzcnt_lat));
    out.push_str(&format!("  \"bswap_lat\": {},\n", p.bswap_lat));
    out.push_str(&format!("  \"bswap_uops\": {},\n", p.bswap_uops));
    out.push_str(&format!("  \"cmov_lat\": {},\n", p.cmov_lat));
    out.push_str(&format!("  \"cmov_uops\": {},\n", p.cmov_uops));
    out.push_str(&format!("  \"setcc_lat\": {},\n", p.setcc_lat));
    out.push_str(&format!("  \"setcc_uops\": {},\n", p.setcc_uops));
    out.push_str(&format!("  \"mov_elim\": {},\n", p.mov_elim));
    out.push_str(&format!("  \"load_l1_lat\": {},\n", p.load_l1_lat));
    out.push_str(&format!("  \"load_l2_lat\": {},\n", p.load_l2_lat));
    out.push_str(&format!("  \"load_l3_lat\": {},\n", p.load_l3_lat));
    out.push_str(&format!("  \"dram_lat\": {},\n", p.dram_lat));
    out.push_str(&format!("  \"store_lat\": {},\n", p.store_lat));
    out.push_str(&format!("  \"stlf_fast_lat\": {},\n", p.stlf_fast_lat));
    out.push_str(&format!("  \"branch_mispredict_cost\": {},\n", p.branch_mispredict_cost));
    out.push_str("  \"measurements\": {\n");
    for (idx, (k, st)) in stats.iter().enumerate() {
        let comma = if idx + 1 < stats.len() { "," } else { "" };
        out.push_str(&format!(
            "    \"{}\": {{\"p5\": {:.3}, \"p10\": {:.3}, \"p50\": {:.3}, \"iqr\": {:.3}}}{comma}\n",
            json_escape(k), st.p5, st.p10, st.p50, st.iqr
        ));
    }
    out.push_str("  }\n");
    out.push_str("}\n");
    out
}

fn render_fit_report(
    cpu_model: &str,
    prior_name: &str,
    counter_mode: &str,
    bursts: u64,
    rows: &[(&'static str, u64, u64, ProbeStat)],
    out_path: Option<&str>,
    use_color: bool,
) -> String {
    let mut out = String::new();
    let _ = writeln!(
        out,
        "{}  {}",
        color::bold(&format!("perf-fit: {cpu_model}"), use_color),
        color::dim(&format!("[base={prior_name}, counter={counter_mode}, bursts={bursts}]"), use_color),
    );
    let _ = writeln!(out);
    let _ = writeln!(
        out,
        "  {}",
        color::bold(
            &format!(
                "{:<24} {:>7} {:>9} {:>9} {:>9} {:>8} {:>7}",
                "parameter", "prior", "fit(p5)", "p5_raw", "p50_med", "IQR", "delta"
            ),
            use_color,
        ),
    );
    let _ = writeln!(out, "  {}", color::rule(79, use_color));
    for (k, old, new_v, st) in rows {
        let d = *new_v as i64 - *old as i64;
        let param_s = color::cyan(&format!("{k:<24}"), use_color);
        let prior_s = color::dim(&format!("{old:>7}"), use_color);
        let fit_raw = format!("{new_v:>9}");
        let fit_s = if d != 0 { color::bold(&fit_raw, use_color) } else { fit_raw };
        let med_s = color::dim(&format!("{:>9.2}", st.p50), use_color);
        let iqr_raw = format!("{:>8.2}", st.iqr);
        let iqr_s = if st.iqr <= 0.5 {
            color::dim(&iqr_raw, use_color)
        } else if st.iqr <= 2.0 {
            color::yellow(&iqr_raw, use_color)
        } else {
            color::bold_red(&iqr_raw, use_color)
        };
        let d_s = color::signed_i64_cell(d, 7, true, use_color);
        let _ = writeln!(out, "  {param_s} {prior_s} {fit_s} {:>9.2} {med_s} {iqr_s} {d_s}", st.p5);
    }
    if let Some(dest) = out_path {
        let _ = writeln!(out, "  {}", color::rule(79, use_color));
        let _ = writeln!(out, "  {} calibrated profile: {dest}", color::bold_green("wrote", use_color));
    }
    out
}

pub fn run(args: &[String]) -> ExitCode {
    let fail = |msg: String| {
        eprintln!("{}: {msg}", color::error_label(color::stderr_enabled()));
        ExitCode::from(1)
    };

    let mut profile_name = "zen3".to_string();
    let mut profile_file: Option<String> = None;
    let mut out_path: Option<String> = None;
    let mut bursts: u64 = 40;
    let mut quick = false;
    let mut as_json = false;

    let mut i = 0usize;
    while i < args.len() {
        match args[i].as_str() {
            "--cpu" => {
                i += 1;
                let Some(v) = args.get(i) else { eprintln!("{USAGE}"); return ExitCode::from(2); };
                profile_name = v.clone();
            }
            "--profile-file" => {
                i += 1;
                let Some(v) = args.get(i) else { eprintln!("{USAGE}"); return ExitCode::from(2); };
                profile_file = Some(v.clone());
            }
            "--out" | "-o" => {
                i += 1;
                let Some(v) = args.get(i) else { eprintln!("{USAGE}"); return ExitCode::from(2); };
                out_path = Some(v.clone());
            }
            "--bursts" => {
                i += 1;
                let Some(v) = args.get(i) else { eprintln!("{USAGE}"); return ExitCode::from(2); };
                match v.parse::<u64>() {
                    Ok(n) if (5..=200).contains(&n) => bursts = n,
                    _ => return fail(format!("invalid --bursts `{v}` (expected 5..=200)")),
                }
            }
            "--quick" => quick = true,
            "--json" => as_json = true,
            "-h" | "--help" => {
                println!("{USAGE}");
                return ExitCode::SUCCESS;
            }
            other => {
                eprintln!("{}: unexpected argument `{other}`", color::error_label(color::stderr_enabled()));
                eprintln!("{USAGE}");
                return ExitCode::from(2);
            }
        }
        i += 1;
    }

    let prior = match CoreProfile::by_name(&profile_name) {
        Ok(p) => p,
        Err(e) => return fail(e),
    };
    let prior = if let Some(ref pf) = profile_file {
        let text = match std::fs::read_to_string(pf) {
            Ok(t) => t,
            Err(e) => return fail(format!("reading profile `{pf}`: {e}")),
        };
        match CoreProfile::from_json_overrides(prior, &text) {
            Ok(p) => p,
            Err(e) => return fail(format!("parsing profile `{pf}`: {e}")),
        }
    } else {
        prior
    };

    // Compile and run the C99/x86-64 microbenchmark probe in `/tmp`.
    let nonce = std::time::SystemTime::now()
        .duration_since(std::time::UNIX_EPOCH)
        .map(|d| d.as_nanos())
        .unwrap_or(0);
    let tmp_dir = PathBuf::from(format!("/tmp/heather-perf-fit-{}-{nonce}", std::process::id()));
    if let Err(e) = std::fs::create_dir_all(&tmp_dir) {
        return fail(format!("creating temp dir {}: {e}", tmp_dir.display()));
    }
    let c_path = tmp_dir.join("probe.c");
    let bin_path = tmp_dir.join("probe");
    if let Err(e) = std::fs::write(&c_path, PROBE_C_SRC) {
        let _ = std::fs::remove_dir_all(&tmp_dir);
        return fail(format!("writing probe source: {e}"));
    }

    let cc = Command::new("gcc")
        .args(["-O2", "-mpopcnt", "-mbmi", "-mlzcnt", c_path.to_str().unwrap(), "-o", bin_path.to_str().unwrap()])
        .output();
    let cc = match cc {
        Ok(o) => o,
        Err(e) => {
            let _ = std::fs::remove_dir_all(&tmp_dir);
            return fail(format!("invoking `gcc` to build calibration probe: {e}"));
        }
    };
    if !cc.status.success() {
        let _ = std::fs::remove_dir_all(&tmp_dir);
        return fail(format!("compiling calibration probe failed:\n{}", String::from_utf8_lossy(&cc.stderr)));
    }

    let mut run_cmd = Command::new(&bin_path);
    run_cmd.args(["--bursts", &bursts.to_string()]);
    if quick {
        run_cmd.arg("--quick");
    }
    let out = match run_cmd.output() {
        Ok(o) => o,
        Err(e) => {
            let _ = std::fs::remove_dir_all(&tmp_dir);
            return fail(format!("running calibration probe: {e}"));
        }
    };
    let _ = std::fs::remove_dir_all(&tmp_dir);
    if !out.status.success() {
        return fail(format!("calibration probe exited with {}: {}", out.status, String::from_utf8_lossy(&out.stderr)));
    }

    let stdout = String::from_utf8_lossy(&out.stdout);
    let mut counter_mode = "unknown".to_string();
    let mut stats: BTreeMap<String, ProbeStat> = BTreeMap::new();
    for line in stdout.lines() {
        if let Some(rest) = line.strip_prefix("COUNTER ") {
            counter_mode = rest.trim().to_string();
        } else if let Some(rest) = line.strip_prefix("PROBE ") {
            let parts: Vec<&str> = rest.split_whitespace().collect();
            if parts.len() == 5
                && let (Ok(p5), Ok(p10), Ok(p50), Ok(iqr)) = (
                    parts[1].parse::<f64>(),
                    parts[2].parse::<f64>(),
                    parts[3].parse::<f64>(),
                    parts[4].parse::<f64>(),
                )
            {
                stats.insert(parts[0].to_string(), ProbeStat { p5, p10, p50, iqr });
            }
        }
    }

    // Merge p5 physical-floor measurements onto the prior profile.
    let mut fitted = prior.clone();
    fitted.name = format!("{}-calibrated", prior.name);
    let round_pos = |x: f64| -> u64 { (x.round() as u64).max(1) };

    let mut rows: Vec<(&'static str, u64, u64, ProbeStat)> = Vec::new();
    let mut apply = |key: &'static str, field: &mut u64| {
        if let Some(st) = stats.get(key) {
            let old = *field;
            let new_val = round_pos(st.p5);
            *field = new_val;
            rows.push((key, old, new_val, st.clone()));
        }
    };
    apply("alu_lat", &mut fitted.alu_lat);
    apply("lea_simple_lat", &mut fitted.lea_simple_lat);
    apply("lea_complex_lat", &mut fitted.lea_complex_lat);
    apply("shift_lat", &mut fitted.shift_lat);
    apply("mul_lat", &mut fitted.mul_lat);
    apply("div_lat", &mut fitted.div_lat);
    apply("popcnt_lat", &mut fitted.popcnt_lat);
    apply("tzcnt_lat", &mut fitted.tzcnt_lat);
    apply("lzcnt_lat", &mut fitted.lzcnt_lat);
    apply("bswap_lat", &mut fitted.bswap_lat);
    apply("cmov_lat", &mut fitted.cmov_lat);
    apply("stlf_fast_lat", &mut fitted.stlf_fast_lat);
    apply("load_l1_lat", &mut fitted.load_l1_lat);
    apply("load_l2_lat", &mut fitted.load_l2_lat);
    apply("load_l3_lat", &mut fitted.load_l3_lat);
    apply("dram_lat", &mut fitted.dram_lat);
    apply("branch_mispredict_cost", &mut fitted.branch_mispredict_cost);

    let cpu_model = host_cpu_model();
    let json = format_profile_json(&fitted, &prior.name, &cpu_model, &counter_mode, bursts, &stats);

    if let Some(ref dest) = out_path {
        if let Some(parent) = std::path::Path::new(dest).parent()
            && !parent.as_os_str().is_empty()
            && let Err(e) = std::fs::create_dir_all(parent)
        {
            return fail(format!("creating output dir {}: {e}", parent.display()));
        }
        if let Err(e) = std::fs::write(dest, &json) {
            return fail(format!("writing calibrated profile `{dest}`: {e}"));
        }
    }

    if as_json {
        print!("{json}");
    } else {
        print!(
            "{}",
            render_fit_report(
                &cpu_model,
                &prior.name,
                &counter_mode,
                bursts,
                &rows,
                out_path.as_deref(),
                color::stdout_enabled(),
            )
        );
    }

    ExitCode::SUCCESS
}

#[cfg(test)]
mod tests {
    use super::{render_fit_report, ProbeStat};
    use crate::color;

    #[test]
    fn perf_fit_plain_and_ansi_layouts_match() {
        let rows = vec![
            ("alu_lat", 1, 1, ProbeStat { p5: 1.00, p10: 1.00, p50: 1.01, iqr: 0.01 }),
            ("branch_mispredict_cost", 13, 17, ProbeStat { p5: 16.82, p10: 16.90, p50: 17.10, iqr: 0.32 }),
            ("dram_lat", 200, 185, ProbeStat { p5: 185.40, p10: 186.10, p50: 189.00, iqr: 3.10 }),
        ];
        let plain = render_fit_report("Ryzen", "zen3", "rdpru(aperf)", 40, &rows, Some("cal.json"), false);
        let ansi = render_fit_report("Ryzen", "zen3", "rdpru(aperf)", 40, &rows, Some("cal.json"), true);
        assert!(!plain.contains('\x1b'));
        assert!(ansi.contains('\x1b'));
        assert!(plain.contains("perf-fit: Ryzen"), "{plain}");
        assert!(plain.contains("branch_mispredict_cost"), "{plain}");
        assert!(plain.contains("wrote calibrated profile: cal.json"), "{plain}");
        assert_eq!(color::strip_ansi(&ansi), plain);
    }
}
