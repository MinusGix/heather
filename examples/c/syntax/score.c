#include <stddef.h>
#include <stdint.h>

uint32_t score(const uint8_t *bytes, size_t count) {
    uint32_t value = 7;
    for (size_t j = 0; j < count; j++)
        value = value * 33 + bytes[j];
    return value;
}
