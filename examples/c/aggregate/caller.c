/* A constructor can copy a pointer without permission to access
   len bytes. Observe the fields individually. Padding is unspecified. */
#include <limits.h>
#include <stdio.h>
#include <uv.h>

static int matches(char *p, unsigned int n) {
    uv_buf_t b = uv_buf_init(p, n);
    return b.base == p && b.len == n;
}

int main(void) {
    char array[32];
    unsigned long calls = 0;
    for (int i = -1; i <= 32; ++i) {
        char *p = i < 0 ? NULL : array + i;
        for (unsigned int j = 0; j < 65536u; ++j) {
            unsigned int x = (j << 16) | j;
            if (!matches(p, x) || !matches(p, j)) return 1;
            calls += 2;
        }
        if (!matches(p, INT_MAX) || !matches(p, 1u << 31) ||
            !matches(p, UINT_MAX - 1u) || !matches(p, UINT_MAX)) return 2;
        calls += 4;
    }
    printf("%lu\n", calls);
    return 0;
}
