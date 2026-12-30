#include <stddef.h>
#include <stdint.h>

typedef size_t (*Search)(const uint8_t *, size_t, uint8_t);

size_t find_byte(const uint8_t *, size_t, uint8_t);
size_t find_in_lanes(const uint8_t *, size_t, uint8_t);
int equal(Search left, Search right);
