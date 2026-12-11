/* Floating-point results and MXCSR status flags from the environment this runs
   in, for comparing environments with one another: a processor, an emulator,
   a binary translator.

   cc -O1 -msse4.1 -mfma -mf16c -static -o env_vectors env_vectors.c
   ./env_vectors > here.tsv            (DAZ and FTZ clear)
   ./env_vectors daz > here_daz.tsv    (DAZ and FTZ set)

   Each line is `op format mode a b c result flags`: operands and result as hex
   bit patterns, flags the six status bits of MXCSR after the one instruction
   (01 invalid, 02 denormal operand, 04 divide by zero, 08 overflow,
   10 underflow, 20 inexact), cleared before it. Exceptions are masked. The
   binary is static so that it can be copied into another environment as it is.

   Beyond host_vectors.c's operations this has the ones emulators are known to
   get wrong: MIN and MAX (the second operand when either is a NaN or both are
   zeros), conversion to integers out of range, ordered and unordered compares,
   and operands that are two different NaNs or a signalling one. FMA and F16C
   rows are left out where CPUID does not report the extension. */
#include <immintrin.h>
#include <stdint.h>
#include <stdio.h>
#include <string.h>

static const char *MODE[4] = {"ne", "dn", "up", "tz"};
static const unsigned RC[4] = {_MM_ROUND_NEAREST, _MM_ROUND_DOWN, _MM_ROUND_UP, _MM_ROUND_TOWARD_ZERO};

static float f32(uint32_t b) { float x; memcpy(&x, &b, 4); return x; }
static double f64(uint64_t b) { double x; memcpy(&x, &b, 8); return x; }
static uint32_t b32(float x) { uint32_t b; memcpy(&b, &x, 4); return b; }
static uint64_t b64(double x) { uint64_t b; memcpy(&b, &x, 8); return b; }
static __m128 ss(uint64_t b) { return _mm_set_ss(f32((uint32_t)b)); }
static __m128d sd(uint64_t b) { return _mm_set_sd(f64(b)); }
static uint64_t ss_bits(__m128 x) { return b32(_mm_cvtss_f32(x)); }
static uint64_t sd_bits(__m128d x) { return b64(_mm_cvtsd_f64(x)); }

/* One instruction between a write and a read of MXCSR. The empty asm statements
   keep the compiler from moving or folding the operation across them. */
static unsigned base, status;
#define HIDE(x) __asm__ volatile("" : "+x"(x))
#define BEGIN _mm_setcsr(base)
#define END status = _mm_getcsr() & 0x3f
#define OP1(name, R, T, expr) __attribute__((noinline)) static R name(T a) \
    { BEGIN; HIDE(a); R r = expr; END; return r; }
#define OP2(name, R, T, expr) __attribute__((noinline)) static R name(T a, T b) \
    { BEGIN; HIDE(a); HIDE(b); R r = expr; END; return r; }
#define OP3(name, R, T, expr) __attribute__((noinline, target("fma"))) static R name(T a, T b, T c) \
    { BEGIN; HIDE(a); HIDE(b); HIDE(c); R r = expr; END; return r; }
OP2(add_s, __m128, __m128, _mm_add_ss(a, b)) OP2(add_d, __m128d, __m128d, _mm_add_sd(a, b))
OP2(sub_s, __m128, __m128, _mm_sub_ss(a, b)) OP2(sub_d, __m128d, __m128d, _mm_sub_sd(a, b))
OP2(mul_s, __m128, __m128, _mm_mul_ss(a, b)) OP2(mul_d, __m128d, __m128d, _mm_mul_sd(a, b))
OP2(div_s, __m128, __m128, _mm_div_ss(a, b)) OP2(div_d, __m128d, __m128d, _mm_div_sd(a, b))
OP2(min_s, __m128, __m128, _mm_min_ss(a, b)) OP2(min_d, __m128d, __m128d, _mm_min_sd(a, b))
OP2(max_s, __m128, __m128, _mm_max_ss(a, b)) OP2(max_d, __m128d, __m128d, _mm_max_sd(a, b))
OP1(sqrt_s, __m128, __m128, _mm_sqrt_ss(a)) OP1(sqrt_d, __m128d, __m128d, _mm_sqrt_sd(a, a))
OP3(fma_s, __m128, __m128, _mm_fmadd_ss(a, b, c)) OP3(fma_d, __m128d, __m128d, _mm_fmadd_sd(a, b, c))
OP1(widen, __m128d, __m128, _mm_cvtss_sd(_mm_setzero_pd(), a))
OP1(narrow, __m128, __m128d, _mm_cvtsd_ss(_mm_setzero_ps(), a))
OP1(trunc32_s, int, __m128, _mm_cvttss_si32(a)) OP1(trunc64_s, long long, __m128, _mm_cvttss_si64(a))
OP1(round32_s, int, __m128, _mm_cvtss_si32(a)) OP1(trunc64_d, long long, __m128d, _mm_cvttsd_si64(a))
/* Greater, equal and less as three bits: an unordered pair reads 2 (equal alone is how UCOMISS reports it
   through these intrinsics, which read ZF, PF and CF). */
OP2(ucomi_s, unsigned, __m128,
    (unsigned)_mm_ucomigt_ss(a, b) | (unsigned)_mm_ucomieq_ss(a, b) << 1 | (unsigned)_mm_ucomilt_ss(a, b) << 2)
OP2(comi_s, unsigned, __m128,
    (unsigned)_mm_comigt_ss(a, b) | (unsigned)_mm_comieq_ss(a, b) << 1 | (unsigned)_mm_comilt_ss(a, b) << 2)
__attribute__((noinline, target("f16c"))) static unsigned to_half(__m128 a)
    { BEGIN; HIDE(a); __m128i r = _mm_cvtps_ph(a, _MM_FROUND_CUR_DIRECTION); END; return (uint16_t)_mm_extract_epi16(r, 0); }
__attribute__((noinline, target("f16c"))) static __m128 from_half(__m128i a)
    { BEGIN; __m128 r = _mm_cvtph_ps(a); HIDE(r); END; return r; }

/* The operand grid of a format with F fraction bits and E exponent bits: host_vectors.c's, and after it a
   quiet NaN with a payload, a signalling NaN, and values at and beside the integer conversion limits. */
static int grid(int F, int E, uint64_t *v) {
    uint64_t one = (uint64_t)((1 << (E - 1)) - 1) << F, top = (uint64_t)((1 << E) - 1) << F, sign = 1ull << (F + E);
    uint64_t ulp = 1, half = 1ull << (F - 1), lsb_exp = 1ull << F;
    uint64_t pos[] = {
        0, 1, 2, half, lsb_exp - 1, lsb_exp, lsb_exp + 1,
        one, one + ulp, one + 2 * ulp, one - ulp, one + half,
        one + lsb_exp, one + lsb_exp + half, one - lsb_exp,
        one - (uint64_t)F * lsb_exp,
        one - (uint64_t)(F + 1) * lsb_exp,
        one - (uint64_t)(F + 1) * lsb_exp + ulp,
        one - (uint64_t)(F + 2) * lsb_exp + half,
        one - (uint64_t)(F + 2) * lsb_exp,
        top - lsb_exp, top - lsb_exp + (lsb_exp - 1), top - lsb_exp + (lsb_exp - 2),
        one + ((one >> F) / 2 + 1) * lsb_exp,
        one - ((one >> F) / 2 + 1) * lsb_exp,
        one + lsb_exp + (half | (half >> 1) | 5),
        one - 2 * lsb_exp + (0x5555555555555555ull & (lsb_exp - 1)),
        top, top | half,                                                /* infinity, the quiet NaN with no payload */
        top | half | 0x123, top | 0x56,                                 /* a quiet NaN with a payload, a signalling NaN */
        one + 31 * lsb_exp, one + 31 * lsb_exp - ulp,                   /* 2^31 and the value below it */
        one + 63 * lsb_exp, one + 63 * lsb_exp - ulp,                   /* 2^63 and the value below it */
        one + lsb_exp + half + (half >> 1), one + lsb_exp + (half >> 1), /* 3.5 and 2.5: ties for a rounding conversion */
    };
    int n = 0, k = sizeof pos / sizeof *pos;
    for (int i = 0; i < k; i++) v[n++] = pos[i];
    int negs[] = {0, 1, 4, 5, 7, 8, 10, 11, 13, 16, 17, 21, 23, 26, 27, 28, 29, 30, 31, 33, 35, 36};
    for (unsigned i = 0; i < sizeof negs / sizeof *negs; i++) v[n++] = pos[negs[i]] | sign;
    return n;
}

static void row(const char *op, const char *fmt, int m, int na, uint64_t a, uint64_t b, uint64_t c, uint64_t e) {
    printf("%s\t%s\t%s\t%llx\t", op, fmt, MODE[m], (unsigned long long)a);
    if (na > 1) printf("%llx\t", (unsigned long long)b); else printf("-\t");
    if (na > 2) printf("%llx\t", (unsigned long long)c); else printf("-\t");
    printf("%llx\t%02x\n", (unsigned long long)e, status);
}

int main(int argc, char **argv) {
    uint64_t s[80], d[80], h[80];
    int ns = grid(23, 8, s), nd = grid(52, 11, d), nh = grid(10, 5, h);
    int daz = argc > 1 && strcmp(argv[1], "daz") == 0;
    __builtin_cpu_init();
    int has_fma = __builtin_cpu_supports("fma"), has_f16c = __builtin_cpu_supports("f16c");
    fprintf(stderr, "fma %s, f16c %s, daz and ftz %s\n", has_fma ? "yes" : "no", has_f16c ? "yes" : "no", daz ? "set" : "clear");
    for (int m = 0; m < 4; m++) {
        base = 0x1f80 | RC[m] | (daz ? 0x8040 : 0);
        for (int i = 0; i < ns; i++) {
            uint64_t e;
            e = ss_bits(sqrt_s(ss(s[i]))); row("sqrt", "b32", m, 1, s[i], 0, 0, e);
            e = sd_bits(widen(ss(s[i]))); row("convert", "b32>b64", m, 1, s[i], 0, 0, e);
            if (has_f16c) { e = to_half(ss(s[i])); row("convert", "b32>b16", m, 1, s[i], 0, 0, e); }
            e = (uint32_t)trunc32_s(ss(s[i])); row("trunc", "b32>i32", m, 1, s[i], 0, 0, e);
            e = (uint32_t)round32_s(ss(s[i])); row("round", "b32>i32", m, 1, s[i], 0, 0, e);
            e = (uint64_t)trunc64_s(ss(s[i])); row("trunc", "b32>i64", m, 1, s[i], 0, 0, e);
            for (int j = 0; j < ns; j++) {
                e = ss_bits(add_s(ss(s[i]), ss(s[j]))); row("add", "b32", m, 2, s[i], s[j], 0, e);
                e = ss_bits(sub_s(ss(s[i]), ss(s[j]))); row("sub", "b32", m, 2, s[i], s[j], 0, e);
                e = ss_bits(mul_s(ss(s[i]), ss(s[j]))); row("mul", "b32", m, 2, s[i], s[j], 0, e);
                e = ss_bits(div_s(ss(s[i]), ss(s[j]))); row("div", "b32", m, 2, s[i], s[j], 0, e);
                e = ss_bits(min_s(ss(s[i]), ss(s[j]))); row("min", "b32", m, 2, s[i], s[j], 0, e);
                e = ss_bits(max_s(ss(s[i]), ss(s[j]))); row("max", "b32", m, 2, s[i], s[j], 0, e);
                e = ucomi_s(ss(s[i]), ss(s[j])); row("ucomi", "b32", m, 2, s[i], s[j], 0, e);
                e = comi_s(ss(s[i]), ss(s[j])); row("comi", "b32", m, 2, s[i], s[j], 0, e);
            }
        }
        for (int i = 0; i < nd; i++) {
            uint64_t e;
            e = sd_bits(sqrt_d(sd(d[i]))); row("sqrt", "b64", m, 1, d[i], 0, 0, e);
            e = ss_bits(narrow(sd(d[i]))); row("convert", "b64>b32", m, 1, d[i], 0, 0, e);
            e = (uint64_t)trunc64_d(sd(d[i])); row("trunc", "b64>i64", m, 1, d[i], 0, 0, e);
            for (int j = 0; j < nd; j++) {
                e = sd_bits(add_d(sd(d[i]), sd(d[j]))); row("add", "b64", m, 2, d[i], d[j], 0, e);
                e = sd_bits(sub_d(sd(d[i]), sd(d[j]))); row("sub", "b64", m, 2, d[i], d[j], 0, e);
                e = sd_bits(mul_d(sd(d[i]), sd(d[j]))); row("mul", "b64", m, 2, d[i], d[j], 0, e);
                e = sd_bits(div_d(sd(d[i]), sd(d[j]))); row("div", "b64", m, 2, d[i], d[j], 0, e);
                e = sd_bits(min_d(sd(d[i]), sd(d[j]))); row("min", "b64", m, 2, d[i], d[j], 0, e);
                e = sd_bits(max_d(sd(d[i]), sd(d[j]))); row("max", "b64", m, 2, d[i], d[j], 0, e);
            }
        }
        if (has_f16c) for (int i = 0; i < nh; i++) {
            uint64_t e = ss_bits(from_half(_mm_cvtsi32_si128((int)h[i]))); row("convert", "b16>b32", m, 1, h[i], 0, 0, e);
        }
        /* Fused multiply-add: a few factors against a few addends of either sign, NaNs of each kind among both. */
        int factor[] = {0, 1, 5, 7, 8, 10, 11, 13, 16, 17, 21, 23, 27, 28, 29, 30};
        int addend[] = {0, 1, 7, 8, 15, 16, 21, 27, 28, 30};
        if (has_fma) for (int fi = 0; fi < 16; fi++) for (int fj = 0; fj < 16; fj++) for (unsigned k = 0; k < 20; k++) {
            int i = factor[fi], j = factor[fj], ci = addend[k % 10];
            uint64_t cs = s[ci] | (k < 10 ? 0 : 1ull << 31), cd = d[ci] | (k < 10 ? 0 : 1ull << 63), e;
            e = ss_bits(fma_s(ss(s[i]), ss(s[j]), ss(cs))); row("fma", "b32", m, 3, s[i], s[j], cs, e);
            e = sd_bits(fma_d(sd(d[i]), sd(d[j]), sd(cd))); row("fma", "b64", m, 3, d[i], d[j], cd, e);
        }
    }
    return 0;
}
