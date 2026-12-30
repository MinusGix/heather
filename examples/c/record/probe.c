/* Compile with the corresponding gzlib.c flags. No target executable
   needs to run. Include every field so a change to padding is visible. */
#include "gzguts.h"
#include <limits.h>
#include <stddef.h>
#include <stdint.h>

_Static_assert(CHAR_BIT == 8 && INT_MAX == 2147483647 && INT_MIN == -2147483647 - 1, "int");
_Static_assert(sizeof(int) == 4 && _Alignof(int) == 4, "int layout");
_Static_assert(sizeof(void *) == 8 && _Alignof(void *) == 8, "object pointer");
_Static_assert(_Generic(((gz_state *)0)->mode, int: 1, default: 0), "signed mode");
_Static_assert(_Generic(((gz_state *)0)->past, int: 1, default: 0), "signed past");
_Static_assert(_Generic(((gz_state *)0)->x.pos, int64_t: 1, default: 0), "signed position");
_Static_assert(_Generic(((gz_state *)0)->skip, int64_t: 1, default: 0), "signed skip");
_Static_assert(_Generic(&gztell64, int64_t (*)(gzFile): 1, default: 0), "signed result");
_Static_assert(UINT_MAX == 4294967295u && sizeof(unsigned) == 4 && _Alignof(unsigned) == 4, "unsigned");
_Static_assert(_Generic(((gz_state *)0)->size, unsigned: 1, default: 0), "allocated size");
_Static_assert(_Generic(((gz_state *)0)->want, unsigned: 1, default: 0), "requested size");
_Static_assert(_Generic(&gzbuffer, int (*)(gzFile, unsigned): 1, default: 0), "setter");
_Static_assert(_Alignof(int64_t) == 8, "offset alignment");
_Static_assert(_Generic(&((gz_state *)0)->x, gzFile: 1, default: 0), "public handle");
_Static_assert(_Generic((gz_state *)0, gz_statep: 1, default: 0), "private handle");
_Static_assert(_Generic((uLong)0, unsigned long: 1, default: 0), "uLong");
_Static_assert(_Generic((uInt)0, unsigned int: 1, default: 0), "uInt");
#ifdef _WIN64
_Static_assert(sizeof(uLong) == 4 && _Alignof(uLong) == 4, "LLP64");
#else
_Static_assert(sizeof(uLong) == 8 && _Alignof(uLong) == 8, "LP64");
#endif

#define HEADER(type) sizeof(type), _Alignof(type)
#define PUBLIC(name) offsetof(struct gzFile_s, name)
#define STREAM(name) offsetof(z_stream, name)
#define STATE(name) offsetof(gz_state, name)

const uint32_t gz_layout[] __attribute__((used, section(".layout"))) = {
    HEADER(struct gzFile_s), PUBLIC(have), PUBLIC(next), PUBLIC(pos),
    HEADER(z_stream), STREAM(next_in), STREAM(avail_in), STREAM(total_in),
    STREAM(next_out), STREAM(avail_out), STREAM(total_out), STREAM(msg),
    STREAM(state), STREAM(zalloc), STREAM(zfree), STREAM(opaque),
    STREAM(data_type), STREAM(adler), STREAM(reserved),
    HEADER(gz_state), STATE(x), STATE(mode), STATE(fd), STATE(path),
    STATE(size), STATE(want), STATE(in), STATE(out), STATE(direct),
    STATE(junk), STATE(how), STATE(again), STATE(start), STATE(eof),
    STATE(past), STATE(level), STATE(strategy), STATE(reset), STATE(skip),
    STATE(err), STATE(msg), STATE(strm)
};

_Static_assert(sizeof(gz_layout) == 45 * sizeof(uint32_t), "table shape");
