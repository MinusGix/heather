/* Candidate call conditions. Use each as a separate source import. */
#include <stdint.h>

int small(int32_t index, uint32_t length) {
    return length <= 2147483648u;
}

int one_more(int32_t index, uint32_t length) {
    return length <= 2147483649u;
}

int agreement(int32_t index, uint32_t length) {
    return index >= 0 || index >= length;
}

int representable(int x) {
    return x != -2147483647 - 1;
}
