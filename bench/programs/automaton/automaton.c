#include <stddef.h>
#include <stdint.h>

size_t automaton(const uint8_t (*table)[256], const uint8_t *xs, size_t n, size_t states, size_t accepts) {
    (void)states;  /* Only versions that test each place need to know. */
    size_t state = 1, longest = 0;
    for (size_t i = 0; i < n && state; ) {
        state = table[state][xs[i++]];
        if (state >= accepts) longest = i;
    }
    return longest;
}
