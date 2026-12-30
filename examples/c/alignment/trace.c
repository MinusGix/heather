/* Exercise a real C stack frame and pass the address to another translation unit. */
#include "zlib.h"

z_size_t observed(z_size_t, unsigned char *);

z_size_t measured(z_size_t n) {
    _Alignas(16) unsigned char block[16];
    return observed(n, block);
}
