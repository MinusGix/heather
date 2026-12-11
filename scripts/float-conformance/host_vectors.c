/* Floating-point vectors from the processor this runs on.

   cc -O1 -msse4.1 -mfma -mf16c -o host_vectors host_vectors.c && ./host_vectors > host.tsv

   Each line is `host op format mode a b c expected` (the format gen_probes.py
   reads): the operation is done by one SSE, FMA or F16C instruction, through
   its intrinsic, under the MXCSR rounding mode named, with every exception
   masked and DAZ and FTZ clear. Nothing here computes a result in software, so
   the vectors are independent of any model of IEEE 754, Heather's included.

   The operands are the edges issues/float-conformance-vectors.md lists: signed
   zeros, the subnormal range and its boundary, values one unit and half a unit
   in the last place apart (ties), the overflow threshold, infinities and a NaN. */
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

/* The operand grid of a format with F fraction bits and E exponent bits. */
static int grid(int F, int E, uint64_t *v) {
    uint64_t one = (uint64_t)((1 << (E - 1)) - 1) << F, top = (uint64_t)((1 << E) - 1) << F, sign = 1ull << (F + E);
    uint64_t ulp = 1, half = 1ull << (F - 1), lsb_exp = 1ull << F;
    uint64_t pos[] = {
        0, 1, 2, half, lsb_exp - 1, lsb_exp, lsb_exp + 1,              /* zero, subnormals, least normals */
        one, one + ulp, one + 2 * ulp, one - ulp, one + half,           /* 1, its neighbours, 1.5 */
        one + lsb_exp, one + lsb_exp + half, one - lsb_exp,             /* 2, 3, 1/2 */
        one - (uint64_t)F * lsb_exp,                                    /* 2^-F: one unit in the last place of 1 */
        one - (uint64_t)(F + 1) * lsb_exp,                              /* half a unit: the tie */
        one - (uint64_t)(F + 1) * lsb_exp + ulp,                        /* just over the tie */
        one - (uint64_t)(F + 2) * lsb_exp + half,                       /* three quarters of half a unit */
        one - (uint64_t)(F + 2) * lsb_exp,                              /* a quarter unit */
        top - lsb_exp, top - lsb_exp + (lsb_exp - 1), top - lsb_exp + (lsb_exp - 2), /* 2^emax, largest, next */
        one + ((one >> F) / 2 + 1) * lsb_exp,                           /* past the square root of overflow */
        one - ((one >> F) / 2 + 1) * lsb_exp,                           /* below the square root of underflow */
        one + lsb_exp + (half | (half >> 1) | 5),                       /* an odd-looking 3.5… */
        one - 2 * lsb_exp + (0x5555555555555555ull & (lsb_exp - 1)),    /* about 1/3 */
        top, top | half,                                                /* infinity, a quiet NaN */
    };
    int n = 0, k = sizeof pos / sizeof *pos;
    for (int i = 0; i < k; i++) v[n++] = pos[i];
    int negs[] = {0, 1, 4, 5, 7, 8, 10, 11, 13, 16, 17, 21, 23, 26, 27};
    for (unsigned i = 0; i < sizeof negs / sizeof *negs; i++) v[n++] = pos[negs[i]] | sign;
    return n;
}

static void row(const char *op, const char *fmt, int m, int na, uint64_t a, uint64_t b, uint64_t c, uint64_t e) {
    printf("host\t%s\t%s\t%s\t%llx\t", op, fmt, MODE[m], (unsigned long long)a);
    if (na > 1) printf("%llx\t", (unsigned long long)b); else printf("-\t");
    if (na > 2) printf("%llx\t", (unsigned long long)c); else printf("-\t");
    printf("%llx\n", (unsigned long long)e);
}

int main(void) {
    uint64_t s[64], d[64], h[64];
    int ns = grid(23, 8, s), nd = grid(52, 11, d), nh = grid(10, 5, h);
    _MM_SET_EXCEPTION_MASK(_MM_MASK_MASK);
    _MM_SET_DENORMALS_ZERO_MODE(_MM_DENORMALS_ZERO_OFF);
    _MM_SET_FLUSH_ZERO_MODE(_MM_FLUSH_ZERO_OFF);
    for (int m = 0; m < 4; m++) {
        _MM_SET_ROUNDING_MODE(RC[m]);
        for (int i = 0; i < ns; i++) {
            __m128 a = _mm_set_ss(f32((uint32_t)s[i]));
            row("sqrt", "b32", m, 1, s[i], 0, 0, b32(_mm_cvtss_f32(_mm_sqrt_ss(a))));
            row("convert", "b32>b64", m, 1, s[i], 0, 0, b64(_mm_cvtsd_f64(_mm_cvtss_sd(_mm_setzero_pd(), a))));
            row("convert", "b32>b16", m, 1, s[i], 0, 0,
                (uint16_t)_mm_extract_epi16(_mm_cvtps_ph(a, _MM_FROUND_CUR_DIRECTION), 0));
            for (int j = 0; j < ns; j++) {
                __m128 b = _mm_set_ss(f32((uint32_t)s[j]));
                row("add", "b32", m, 2, s[i], s[j], 0, b32(_mm_cvtss_f32(_mm_add_ss(a, b))));
                row("sub", "b32", m, 2, s[i], s[j], 0, b32(_mm_cvtss_f32(_mm_sub_ss(a, b))));
                row("mul", "b32", m, 2, s[i], s[j], 0, b32(_mm_cvtss_f32(_mm_mul_ss(a, b))));
                row("div", "b32", m, 2, s[i], s[j], 0, b32(_mm_cvtss_f32(_mm_div_ss(a, b))));
            }
        }
        for (int i = 0; i < nd; i++) {
            __m128d a = _mm_set_sd(f64(d[i]));
            row("sqrt", "b64", m, 1, d[i], 0, 0, b64(_mm_cvtsd_f64(_mm_sqrt_sd(a, a))));
            row("convert", "b64>b32", m, 1, d[i], 0, 0, b32(_mm_cvtss_f32(_mm_cvtsd_ss(_mm_setzero_ps(), a))));
            for (int j = 0; j < nd; j++) {
                __m128d b = _mm_set_sd(f64(d[j]));
                row("add", "b64", m, 2, d[i], d[j], 0, b64(_mm_cvtsd_f64(_mm_add_sd(a, b))));
                row("sub", "b64", m, 2, d[i], d[j], 0, b64(_mm_cvtsd_f64(_mm_sub_sd(a, b))));
                row("mul", "b64", m, 2, d[i], d[j], 0, b64(_mm_cvtsd_f64(_mm_mul_sd(a, b))));
                row("div", "b64", m, 2, d[i], d[j], 0, b64(_mm_cvtsd_f64(_mm_div_sd(a, b))));
            }
        }
        for (int i = 0; i < nh; i++) {
            __m128i a = _mm_cvtsi32_si128((int)h[i]);
            row("convert", "b16>b32", m, 1, h[i], 0, 0, b32(_mm_cvtss_f32(_mm_cvtph_ps(a))));
        }
        /* Fused multiply-add: products of a few operands against a few addends of either sign. */
        int factor[] = {0, 1, 5, 7, 8, 10, 11, 13, 16, 17, 21, 23, 27, 28, 29, 35};
        int addend[] = {0, 1, 7, 8, 15, 16, 21, 27};
        for (int fi = 0; fi < 16; fi++) for (int fj = fi; fj < 16; fj++) for (unsigned k = 0; k < 16; k++) {
            int i = factor[fi], j = factor[fj], ci = k < 8 ? addend[k] : addend[k - 8];
            uint64_t cs = s[ci] | (k < 8 ? 0 : 1ull << 31), cd = d[ci] | (k < 8 ? 0 : 1ull << 63);
            row("fma", "b32", m, 3, s[i], s[j], cs,
                b32(_mm_cvtss_f32(_mm_fmadd_ss(_mm_set_ss(f32((uint32_t)s[i])), _mm_set_ss(f32((uint32_t)s[j])), _mm_set_ss(f32((uint32_t)cs))))));
            row("fma", "b64", m, 3, d[i], d[j], cd,
                b64(_mm_cvtsd_f64(_mm_fmadd_sd(_mm_set_sd(f64(d[i])), _mm_set_sd(f64(d[j])), _mm_set_sd(f64(cd))))));
        }
    }
    return 0;
}
