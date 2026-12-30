/* Exercise the library wrapper and its callee through the official header.
   On Linux we also compare the generated declaration in this translation unit. */
#include <inttypes.h>
#include <stdio.h>
#include "zlib.h"

#ifdef _WIN32
_Static_assert(sizeof(uLong) == 4 && sizeof(z_size_t) == 8, "requires LLP64 zlib");
#else
#include "bound.h"
_Static_assert(sizeof(uLong) == 8 && sizeof(z_size_t) == 8, "requires LP64 zlib");
#endif

int main(void) {
    uint64_t n, expected, capped;
    unsigned count = 0;
    int fields;
    while ((fields = scanf("%" SCNu64 " %" SCNu64 " %" SCNu64, &n, &expected, &capped)) == 3) {
        uint64_t wrapper = compressBound((uLong)n);
        uint64_t direct = compressBound_z(n);
        if (wrapper != capped || direct != expected) {
            fprintf(stderr, "input %" PRIu64 ", wrapper %" PRIu64 " (expected %" PRIu64
                    "), direct %" PRIu64 " (expected %" PRIu64 ")\n",
                    n, wrapper, capped, direct, expected);
            return 1;
        }
        count++;
    }
    if (fields != EOF || ferror(stdin) || count == 0) return 2;
    printf("%u pairs passed\n", count);
    return 0;
}
