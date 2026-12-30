// The C caller supplies one count. Heather takes both the available length
// and the search bound. The caller promises n readable bytes.
#include "find_in_lanes.h"
#include "checksum.h"

uint32_t checksum(const uint32_t *xs, size_t n);

size_t find_byte(const uint8_t *xs, size_t n, uint8_t c) {
    return find_in_lanes(xs, n, n, c);
}
