#include <stddef.h>
#include <stdint.h>

/* The automaton of [0-9]+\.[0-9]+ by hand: what kind of byte each is, and where each state goes. */
enum { OTHER, NEWLINE, POINT, DIGIT, KINDS };
enum { START, NUMBER, AFTER_POINT, FOUND, STATES };
static const uint8_t kind[256] = { ['\n'] = NEWLINE, ['.'] = POINT, ['0' ... '9'] = DIGIT };
static const uint8_t next[STATES][KINDS] = {
    [START] = { START, START, START, NUMBER },
    [NUMBER] = { START, START, AFTER_POINT, NUMBER },
    [AFTER_POINT] = { START, START, START, FOUND },
    [FOUND] = { FOUND, START, FOUND, FOUND },
};

size_t grep_count(const uint8_t *xs, size_t n) {
    size_t count = 0;
    uint8_t state = START;
    for (size_t i = 0; i < n; i++) {
        uint8_t k = kind[xs[i]];
        if (state == FOUND && k == NEWLINE) count++;
        state = next[state][k];
    }
    return state == FOUND ? count + 1 : count;
}
