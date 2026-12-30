/* Calls use only ordinary, nonnegative enumerators. Each binary uses one
   enum width throughout. Compare the actual return with both profiles. */
#include <limits.h>
#include <stddef.h>
#include <stdint.h>
#include <stdio.h>
#include <uv.h>

int above(const uv_handle_t*, int);
int above_as_int(const uv_handle_t*, int);

static int as_int(uint32_t bits) {
    return bits <= INT_MAX ? (int)bits : -1 - (int)(UINT32_MAX - bits);
}

static int limit(unsigned i, int value) {
    switch (i) {
    case 0: return INT_MIN;
    case 1: return -1;
    case 2: return 0;
    case 3: return value - 1;
    case 4: return value;
    case 5: return value + 1;
    case 6: return INT_MAX;
    default: return as_int((i - 6u) * UINT32_C(2654435769));
    }
}

int main(void) {
    uv_handle_t handle;
    unsigned count = 0, signed_matches = 0, unsigned_matches = 0, different = 0;
    int value;
    _Static_assert(INT_MAX == INT32_MAX && INT_MIN == INT32_MIN, "int");

    for (value = UV_UNKNOWN_HANDLE; value < (int)UV_HANDLE_TYPE_MAX; value++) {
        unsigned i;
        handle.type = (uv_handle_type)value;
        if ((int)uv_handle_get_type(&handle) != value) return 1;
        for (i = 0; i < 4096 + 7; ++i) {
            int n = limit(i, value);
            int implicit = above(&handle, n);
            int explicit_int = above_as_int(&handle, n);
            int signed_answer = value > n;
            int unsigned_answer = (unsigned)value > (unsigned)n;
            if (explicit_int != signed_answer) return 2;
            if ((implicit != explicit_int) && n >= 0) return 3;
            signed_matches += implicit == signed_answer;
            unsigned_matches += implicit == unsigned_answer;
            different += implicit != explicit_int;
            count++;
        }
    }
    handle.type = UV_TIMER;
    printf("%d %d %d %u %u %u %u %u %u\n",
           (int)uv_handle_get_type(&handle), above(&handle, -1), above_as_int(&handle, -1),
           (unsigned)sizeof(handle.type), (unsigned)offsetof(uv_handle_t, type),
           count, signed_matches, unsigned_matches, different);
    return 0;
}
