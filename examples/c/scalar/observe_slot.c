/* Run the same measured assembly caller with each provider. */
#include <limits.h>
#include <stdint.h>
#include <stdio.h>

struct observed {
    uint64_t result;
    uint64_t slot;
};

extern struct observed observe_slot(int);

int main(void) {
    const int edge[] = {INT_MIN, INT_MIN + 1, -4095, -1, 0, 1, 4095, INT_MAX};
    unsigned nonzero = 0;
    for (unsigned i = 0; i < 65544; ++i) {
        int x = i < 8 ? edge[i] : (int)(i - 8) - 32768;
        struct observed call = observe_slot(x);
        if (call.result != (uint32_t)(x > 0 ? -x : x))
            return 1;
        if (call.slot != 0) {
            if (call.slot % 16 != 0)
                return 2;
            nonzero++;
        }
    }
    printf("65544 translations, %u nonzero slots\n", nonzero);
    return 0;
}
