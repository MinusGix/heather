/* Exercise the library wrapper and its callee through the official header.
   The generated declaration must also be accepted in this translation unit. */
#include <inttypes.h>
#include <stdio.h>
#include "zlib.h"
#include "bound.h"

_Static_assert(sizeof(uLong) == 8 && sizeof(z_size_t) == 8, "requires LP64 zlib");

int main(void) {
    uint64_t n, expected;
    unsigned count = 0;
    int fields;
    while ((fields = scanf("%" SCNu64 " %" SCNu64, &n, &expected)) == 2) {
        uint64_t wrapper = compressBound(n);
        uint64_t direct = compressBound_z(n);
        if (wrapper != expected || direct != expected) {
            fprintf(stderr, "input %" PRIu64 ", expected %" PRIu64
                    ", wrapper %" PRIu64 ", direct %" PRIu64 "\n",
                    n, expected, wrapper, direct);
            return 1;
        }
        count++;
    }
    if (fields != EOF || ferror(stdin) || count == 0) return 2;
    printf("%u pairs passed\n", count);
    return 0;
}
