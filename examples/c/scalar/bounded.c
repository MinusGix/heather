#include <stdint.h>

int in_range(int32_t index, uint32_t length);

int bounded(int32_t index, uint32_t length) {
    return in_range(index, length > 2147483648u ? 2147483648u : length);
}

int one_extra(int32_t index, uint32_t length) {
    return in_range(index, length > 2147483649u ? 2147483649u : length);
}
