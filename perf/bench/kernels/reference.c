// Algorithm peers for the owned examples. All patterns fit in one word.
#include "kernels.h"

// Wagner-Fischer with a single row. Also the independent oracle for Myers.
uint64_t c_row(const uint8_t *p, uint64_t m, const uint8_t *s, uint64_t n) {
    uint64_t row[65];
    for (uint64_t i = 0; i <= m; ++i) row[i] = i;
    for (uint64_t j = 0; j < n; ++j) {
        uint64_t diag = row[0]++;
        for (uint64_t i = 1; i <= m; ++i) {
            uint64_t old = row[i];
            uint64_t insert = 1 + (old < row[i-1] ? old : row[i-1]);
            uint64_t subst = diag + (p[i-1] != s[j]);
            row[i] = insert < subst ? insert : subst;
            diag = old;
        }
    }
    return row[m];
}

void c_masks(uint64_t *table, uint64_t len, const uint8_t *p, uint64_t m) {
    for (uint64_t i = 0; i < m; ++i)
        if (p[i] < len) table[p[i]] |= UINT64_C(1) << i;
}

// Myers, scoring the final column with two POPCNTs like Heather.
uint64_t c_scan(const uint64_t *table, uint64_t len, const uint8_t *s, uint64_t n, uint64_t m) {
    uint64_t up = UINT64_MAX, down = 0;
    for (uint64_t i = 0; i < n; ++i) {
        uint64_t eq = s[i] < len ? table[s[i]] : 0;
        uint64_t x = eq | down;
        uint64_t matches = (((eq & up) + up) ^ up) | eq;
        uint64_t plus = ((down | ~(matches | up)) << 1) | 1;
        uint64_t minus = (up & matches) << 1;
        up = minus | ~(x | plus);
        down = plus & x;
    }
    uint64_t active = m == 64 ? UINT64_MAX : (UINT64_C(1) << m) - 1;
    return n + __builtin_popcountll(up & active) - __builtin_popcountll(down & active);
}

// Same scan with the 256-entry precondition of the specialization experiment.
uint64_t c_scan_fixed(const uint64_t *table, uint64_t len, const uint8_t *s, uint64_t n, uint64_t m) {
    (void)len;
    return c_scan(table, 256, s, n, m);
}

// Keep the original Myers scan above as a control. These two wrappers
// give the compiler the complemented mask alone and then the result
// of both word rewrites as well. Both accept short tables.
static inline uint64_t scan_keep(const uint64_t *table, uint64_t len, const uint8_t *s,
                                 uint64_t n, uint64_t m, int carry) {
    uint64_t up = UINT64_MAX, down = 0;
    for (uint64_t i = 0; i < n; ++i) {
        uint64_t eq = s[i] < len ? table[s[i]] : 0;
        uint64_t x = eq | down;
        uint64_t overlap = eq & up;
        uint64_t sum = overlap + up;
        uint64_t delta = sum ^ up;
        uint64_t keep = (((carry ? sum : delta) | (eq | up)) & ~down) << 1;
        uint64_t minus = carry ? (delta ^ overlap) : ((up & (delta | eq)) << 1);
        up = minus | (~x & keep);
        down = ~keep & x;
    }
    uint64_t active = m == 64 ? UINT64_MAX : (UINT64_C(1) << m) - 1;
    return n + __builtin_popcountll(up & active) - __builtin_popcountll(down & active);
}

uint64_t c_scan_keep(const uint64_t *table, uint64_t len, const uint8_t *s, uint64_t n, uint64_t m) {
    return scan_keep(table, len, s, n, m, 0);
}

uint64_t c_scan_carry(const uint64_t *table, uint64_t len, const uint8_t *s, uint64_t n, uint64_t m) {
    return scan_keep(table, len, s, n, m, 1);
}

uint64_t c_distance_carry(const uint8_t *p, uint64_t m, const uint8_t *s, uint64_t n) {
    uint64_t table[256] = {0};
    c_masks(table, 256, p, m);
    return c_scan_carry(table, 256, s, n, m);
}

uint64_t c_distance(const uint8_t *p, uint64_t m, const uint8_t *s, uint64_t n) {
    uint64_t table[256] = {0};
    c_masks(table, 256, p, m);
    return c_scan(table, 256, s, n, m);
}

void c_crc_table(uint32_t *table, uint64_t len) {
    for (uint32_t i = 0; i < 256 && i < len; ++i) {
        uint32_t x = i;
        for (int k = 0; k < 8; ++k) x = (x >> 1) ^ (0xedb88320u & -(x & 1u));
        table[i] = x;
    }
}

uint32_t c_crc_update(const uint32_t *table, uint64_t len, const uint8_t *s, uint64_t n, uint32_t crc) {
    for (uint64_t i = 0; i < n; ++i) {
        uint8_t b = crc ^ s[i];
        crc = (crc >> 8) ^ (b < len ? table[b] : 0);
    }
    return crc;
}

uint32_t c_crc32(uint32_t crc, const uint8_t *s, uint64_t n) {
    uint32_t table[256];
    c_crc_table(table, 256);
    return ~c_crc_update(table, 256, s, n, ~crc);
}
