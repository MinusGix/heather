/* Compile with sibling-call optimization disabled so the extra call remains. */
#include "zlib.h"

z_size_t via_c(z_size_t n) {
    return compressBound_z(n);
}
