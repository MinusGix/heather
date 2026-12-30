/* Track only the address residue. Never read the bytes of the block. */
#include <inttypes.h>
#include <stdio.h>
#include "zlib.h"
#include "wrapper.h"

z_size_t via_c(z_size_t);
z_size_t __real_compressBound_z(z_size_t);
static volatile unsigned seen;

z_size_t observed(z_size_t n, unsigned char *p) {
    seen = (unsigned)((uintptr_t)p & 15);
    return __real_compressBound_z(n);
}

int main(void) {
    uint64_t n, expected, capped;
    unsigned counts[3][16] = {{0}};
    unsigned trials = 0;
    int fields;
    while ((fields = scanf("%" SCNu64 " %" SCNu64 " %" SCNu64, &n, &expected, &capped)) == 3) {
        seen = 16;
        if (compressBound_z(n) != expected || seen >= 16) return 1;
        counts[0][seen]++;
        seen = 16;
        if (via_c(n) != expected || seen >= 16) return 2;
        counts[1][seen]++;
        seen = 16;
        if (checked_bound(n) != expected || seen >= 16) return 3;
        counts[2][seen]++;
        trials++;
    }
    if (fields != EOF || ferror(stdin) || trials == 0) return 4;
    printf("%u", trials);
    for (unsigned i = 0; i < 3; i++) printf(" %u %u", counts[i][0], counts[i][8]);
    putchar('\n');
    return 0;
}
