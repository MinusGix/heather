/* Exercise both libuv implementations. Compute expected low bits without
   using the implementation-defined signed conversion under test. */
#include <limits.h>
#include <stdint.h>
#include <stdio.h>
#include <uv.h>

static uint64_t sample(unsigned i) {
    switch (i) {
    case 0: return 0;
    case 1: return 1;
    case 2: return UINT64_MAX;
    case 3: return INT32_MAX;
    case 4: return UINT64_C(1) << 31;
    case 5: return UINT64_MAX - (UINT64_C(1) << 31);
    case 6: return UINT64_MAX - INT32_MAX;
    case 7: return UINT64_MAX - INT32_MAX + 1;
    case 8: return UINT32_MAX;
    case 9: return UINT64_C(1) << 32;
    case 10: return INT64_MAX;
    case 11: return (UINT64_C(1) << 63) + 1;
    case 12: return UINT64_C(1) << 63;
    default: return (uint64_t)(i - 12) * UINT64_C(11400714819323198485);
    }
}

static int as_int(uint32_t x) {
    return x <= INT_MAX ? (int)x : -1 - (int)(UINT32_MAX - x);
}

int main(void) {
    uv_fs_t request;
    unsigned i, exact = 0, converted = 0, skipped = 0;
    _Static_assert(INT_MAX == INT32_MAX && INT_MIN == INT32_MIN, "int");
    for (i = 0; i < 65536 + 13; i++) {
        uint64_t bits = sample(i);
        uint32_t low;
        int in_range;
#ifdef _WIN32
        _Static_assert(sizeof(request.sys_errno_) == 4, "DWORD");
        request.sys_errno_ = low = (uint32_t)bits;
        in_range = low <= INT_MAX;
#else
        _Static_assert(sizeof(request.result) == 8, "ssize_t");
        int64_t value = bits <= INT64_MAX ? (int64_t)bits : -1 - (int64_t)(UINT64_MAX - bits);
        if (value == INT64_MIN) {
            /* The C negation would overflow before the return conversion. */
            skipped++;
            continue;
        }
        request.result = value;
        low = 0u - (uint32_t)bits;
        in_range = -value >= INT_MIN && -value <= INT_MAX;
#endif
        if (uv_fs_get_system_error(&request) != as_int(low)) return 1;
        if (in_range) exact++;
        else converted++;
    }
    printf("%u in range, %u converted, %u undefined cases skipped\n", exact, converted, skipped);
    return !exact || !converted;
}
