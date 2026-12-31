/* Keep this translation unit fixed across both providers. */
#include <stdint.h>
#include <stdio.h>

int bounded(int32_t index, uint32_t length);
int one_extra(int32_t index, uint32_t length);

int main(void) {
    const int32_t indices[] = {INT32_MIN, INT32_MIN + 1, -2, -1, 0, 1, 2, INT32_MAX};
    const uint32_t lengths[] = {0, 1, 2, 3, 2147483646u, 2147483647u, 2147483648u,
                                2147483649u, 2147483650u, UINT32_MAX - 1, UINT32_MAX};
    unsigned calls = 0, changes = 0;
    for (size_t i = 0; i < sizeof indices / sizeof indices[0]; i++) {
        for (size_t j = 0; j < sizeof lengths / sizeof lengths[0]; j++) {
            int32_t x = indices[i];
            uint32_t n = lengths[j];
            int before = x >= 0 && (uint32_t)x < n;
            int a = bounded(x, n);
            int b = one_extra(x, n);
            if (a != before)
                return 1;
            if (a != b) {
                if (x != INT32_MIN || n <= 2147483648u || b != 1)
                    return 2;
                changes++;
            }
            calls += 2;
        }
    }
    printf("%u calls, %u changes\n", calls, changes);
    return 0;
}
