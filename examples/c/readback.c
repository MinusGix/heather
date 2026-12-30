/* A caller that can notice a lost store, an overrun or a wrong result.
   Exercise disjoint ranges in either order in a single allocation. */
#include <stddef.h>
#include <stdint.h>
#include <stdio.h>
#include <string.h>

size_t copy_find(uint8_t *to, const uint8_t *from, size_t n, uint8_t c);

enum { limit = 128, guard = 13, room = 2 * limit + 3 * guard };

static int test(size_t n, size_t hit, size_t gap, int reverse) {
    uint8_t data[room], expected[room];
    size_t first = guard, second = first + n + gap;
    size_t src = reverse ? second : first;
    size_t dst = reverse ? first : second;
    for (size_t i = 0; i < sizeof data; i++) data[i] = (uint8_t)(i * 61);
    for (size_t i = 0; i < n; i++) data[src + i] = i >= hit ? 255 : (uint8_t)i;
    memcpy(expected, data, sizeof data);
    memcpy(expected + dst, data + src, n);
    return copy_find(data + dst, data + src, n, 255) == hit &&
           memcmp(data, expected, sizeof data) == 0;
}

int main(void) {
    uint8_t src[limit], dst[limit];
    if (copy_find(NULL, NULL, 0, 42) != 0 ||
        copy_find(dst + limit, src + limit, 0, 0) != 0) return 1;
    unsigned count = 2;
    for (size_t n = 1; n <= limit; n++) {
        /* Each successful call initializes a byte that wasn't readable before. */
        src[n - 1] = (uint8_t)(n - 1);
        if (copy_find(dst, src, n, src[n - 1]) != n - 1 || memcmp(dst, src, n)) return 2;
        count++;
        for (size_t i = 0; i <= n; i++) {
            for (int reverse = 0; reverse <= 1; reverse++) {
                if (!test(n, i, 0, reverse) || !test(n, i, guard, reverse)) return 3;
                count += 2;
            }
        }
    }
    printf("%u copy and search calls passed\n", count);
    return 0;
}
