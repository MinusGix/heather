/* The D2c census corpus (docs/native/verified-drop-in-equivalence-design.md
 * §6.1): leaf string, memory, checksum and arithmetic routines in the shape
 * of Linux's lib/ (string.c, crc32, hweight, gcd, int_sqrt, bsearch,
 * memweight, hexdump) and zlib's adler32, written fresh here and compiled
 * as kernel code is, `gcc -O2 -mno-red-zone -mno-sse -c` (Ubuntu's GCC adds
 * CET's endbr64). `heather audit-obj` over the object measures which x86
 * forms the model still lacks; census_gcc13.s is GCC 13's code for it, for
 * machines without GCC 13. No function calls another or libc, so what is
 * gray is the instruction set or the ABI, not linking. */
#include <stddef.h>
#include <stdint.h>

/* string.c */
size_t k_strlen(const char *s) { const char *p = s; while (*p) p++; return p - s; }
size_t k_strnlen(const char *s, size_t n) { const char *p = s; while (n-- && *p) p++; return p - s; }
int k_strcmp(const char *a, const char *b) {
    unsigned char c1, c2;
    for (;;) { c1 = *a++; c2 = *b++; if (c1 != c2) return c1 < c2 ? -1 : 1; if (!c1) return 0; }
}
int k_strncmp(const char *a, const char *b, size_t n) {
    unsigned char c1, c2;
    while (n) { c1 = *a++; c2 = *b++; if (c1 != c2) return c1 < c2 ? -1 : 1; if (!c1) break; n--; }
    return 0;
}
char *k_strchr(const char *s, int c) { for (; *s != (char)c; ++s) if (*s == '\0') return 0; return (char *)s; }
char *k_strrchr(const char *s, int c) { const char *last = 0; do { if (*s == (char)c) last = s; } while (*s++); return (char *)last; }
char *k_strcpy(char *d, const char *s) { char *t = d; while ((*d++ = *s++) != '\0') ; return t; }
size_t k_strspn(const char *s, const char *accept) {
    const char *p;
    for (p = s; *p != '\0'; ++p) { const char *a; for (a = accept; *a != '\0'; ++a) if (*p == *a) break; if (*a == '\0') return p - s; }
    return p - s;
}
void *k_memset(void *s, int c, size_t n) { char *x = s; while (n--) *x++ = c; return s; }
void *k_memcpy(void *d, const void *s, size_t n) { char *t = d; const char *f = s; while (n--) *t++ = *f++; return d; }
void *k_memmove(void *d, const void *s, size_t n) {
    char *t; const char *f;
    if (d <= s) { t = d; f = s; while (n--) *t++ = *f++; }
    else { t = (char *)d + n; f = (const char *)s + n; while (n--) *--t = *--f; }
    return d;
}
int k_memcmp(const void *a, const void *b, size_t n) {
    const unsigned char *p = a, *q = b; int r = 0;
    for (; n > 0; ++p, ++q, n--) if ((r = *p - *q) != 0) break;
    return r;
}
void *k_memchr(const void *s, int c, size_t n) {
    const unsigned char *p = s;
    while (n-- != 0) { if ((unsigned char)c == *p++) return (void *)(p - 1); }
    return 0;
}
void *k_memscan(void *addr, int c, size_t size) {
    unsigned char *p = addr;
    while (size) { if (*p == (unsigned char)c) return (void *)p; p++; size--; }
    return (void *)p;
}
size_t k_memweight(const uint64_t *w, size_t n) {
    size_t r = 0;
    for (size_t i = 0; i < n; i++) { uint64_t x = w[i]; while (x) { x &= x - 1; r++; } }
    return r;
}

/* checksums */
uint32_t k_adler32(uint32_t adler, const uint8_t *buf, size_t len) {
    uint32_t a = adler & 0xffff, b = adler >> 16;
    for (size_t i = 0; i < len; i++) { a = (a + buf[i]) % 65521; b = (b + a) % 65521; }
    return (b << 16) | a;
}
uint32_t k_crc32_le_bits(uint32_t crc, const uint8_t *p, size_t len) {
    while (len--) { crc ^= *p++; for (int i = 0; i < 8; i++) crc = (crc >> 1) ^ ((crc & 1) ? 0xedb88320 : 0); }
    return crc;
}
uint16_t k_crc16_bits(uint16_t crc, const uint8_t *p, size_t len) {
    while (len--) { crc ^= *p++; for (int i = 0; i < 8; i++) crc = (crc & 1) ? (crc >> 1) ^ 0xa001 : crc >> 1; }
    return crc;
}
uint32_t k_fletcher32(const uint16_t *data, size_t words) {
    uint32_t a = 0xffff, b = 0xffff;
    for (size_t i = 0; i < words; i++) { a += data[i]; b += a; a = (a & 0xffff) + (a >> 16); b = (b & 0xffff) + (b >> 16); }
    return (b << 16) | a;
}
uint16_t k_csum16(const uint16_t *p, size_t words) {
    uint64_t sum = 0;
    for (size_t i = 0; i < words; i++) sum += p[i];
    while (sum >> 16) sum = (sum & 0xffff) + (sum >> 16);
    return (uint16_t)~sum;
}
uint32_t k_csum_add32(const uint32_t *p, size_t n) {
    uint32_t sum = 0;
    for (size_t i = 0; i < n; i++) { uint32_t v = p[i]; sum += v; sum += (sum < v); }
    return sum;
}
uint64_t k_sum_words(const uint64_t *p, size_t n) { uint64_t s = 0; for (size_t i = 0; i < n; i++) s += p[i]; return s; }
uint32_t k_jhash_mix(uint32_t a, uint32_t b, uint32_t c) {
    a -= c; a ^= (c << 4) | (c >> 28); c += b;
    b -= a; b ^= (a << 6) | (a >> 26); a += c;
    c -= b; c ^= (b << 8) | (b >> 24); b += a;
    return c;
}
uint32_t k_fnv1a(const uint8_t *p, size_t n) { uint32_t h = 2166136261u; for (size_t i = 0; i < n; i++) { h ^= p[i]; h *= 16777619u; } return h; }

/* bits and arithmetic (hweight.c, gcd.c, int_sqrt.c) */
unsigned k_hweight64(uint64_t w) {
    w -= (w >> 1) & 0x5555555555555555ull;
    w = (w & 0x3333333333333333ull) + ((w >> 2) & 0x3333333333333333ull);
    w = (w + (w >> 4)) & 0x0f0f0f0f0f0f0f0full;
    return (w * 0x0101010101010101ull) >> 56;
}
unsigned long k_gcd(unsigned long a, unsigned long b) { while (b) { unsigned long t = a % b; a = b; b = t; } return a; }
unsigned long k_int_sqrt(unsigned long x) {
    unsigned long b, m, y = 0;
    if (x <= 1) return x;
    m = 1UL << (63 & ~1UL);
    while (m != 0) { b = y + m; y >>= 1; if (x >= b) { x -= b; y += m; } m >>= 2; }
    return y;
}
uint32_t k_rol32(uint32_t w, unsigned s) { return (w << (s & 31)) | (w >> ((-s) & 31)); }
uint16_t k_swab16(uint16_t x) { return (uint16_t)((x << 8) | (x >> 8)); }
uint32_t k_get_le32(const uint8_t *p) { return p[0] | (p[1] << 8) | (p[2] << 16) | ((uint32_t)p[3] << 24); }
void k_put_le16(uint8_t *p, uint16_t v) { p[0] = (uint8_t)v; p[1] = (uint8_t)(v >> 8); }
int k_hex_to_bin(unsigned char ch) {
    unsigned char c = ch | 0x20;
    if (ch >= '0' && ch <= '9') return ch - '0';
    if (c >= 'a' && c <= 'f') return c - 'a' + 10;
    return -1;
}
uint64_t k_parse_u64(const char *s) { uint64_t v = 0; while (*s >= '0' && *s <= '9') v = v * 10 + (uint64_t)(*s++ - '0'); return v; }
unsigned long k_find_first_bit(const unsigned long *addr, unsigned long size) {
    for (unsigned long i = 0; i * 64 < size; i++) if (addr[i]) { unsigned long b = i * 64 + __builtin_ctzl(addr[i]); return b < size ? b : size; }
    return size;
}
long k_bsearch_u64(const uint64_t *a, size_t n, uint64_t key) {
    size_t lo = 0, hi = n;
    while (lo < hi) { size_t mid = lo + (hi - lo) / 2; if (a[mid] == key) return (long)mid; if (a[mid] < key) lo = mid + 1; else hi = mid; }
    return -1;
}
uint64_t k_max_array(const uint64_t *a, size_t n) { uint64_t m = 0; for (size_t i = 0; i < n; i++) if (a[i] > m) m = a[i]; return m; }
size_t k_count_byte(const uint8_t *p, size_t n, uint8_t c) { size_t k = 0; for (size_t i = 0; i < n; i++) k += (p[i] == c); return k; }
void k_reverse_bytes(uint8_t *p, size_t n) { if (n < 2) return; for (size_t i = 0, j = n - 1; i < j; i++, j--) { uint8_t t = p[i]; p[i] = p[j]; p[j] = t; } }
void k_add_u64(uint64_t *dst, const uint64_t *src, size_t n) { for (size_t i = 0; i < n; i++) dst[i] += src[i]; }
