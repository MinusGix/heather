/* Every input sent to a C implementation here is in its domain. */
#include <limits.h>
#include <stdio.h>

int has_successor(int);
int lesser(int, int);
unsigned mix(unsigned, unsigned);
int guarded(int);

int main(void) {
    const int edges[] = {INT_MIN, INT_MIN + 1, -1, 0, 1, INT_MAX - 1, INT_MAX};
    unsigned skipped = 0;
    for (int i = 0; i < 65543; i++) {
        int x = i < 7 ? edges[i] : i - 7 - 32768;
        int y = edges[i % 7];
        if (lesser(x, y) != (x <= y ? x : y) ||
            mix(x, y) != (((unsigned)x ^ (unsigned)y) + 0x80000000u) ||
            guarded(x) != 1)
            return 1;
#ifndef WRAPPED_PROVIDER
        if (x == INT_MAX) {
            skipped++;
            continue;
        }
#endif
        if (has_successor(x) != (x < INT_MAX))
            return 2;
    }
    printf("%u calls, %u skipped\n", 4 * 65543 - skipped, skipped);
    return 0;
}
