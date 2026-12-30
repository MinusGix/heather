// Resolve both names in the linked image. Compare them here, ask
// the two C callers in the DLL and exercise both search functions.
#include <windows.h>
#include <stdio.h>
#include <string.h>

#include "check.h"

typedef int (*Question)(void);

static unsigned trial(Search a, Search b) {
    const uint8_t alphabet[] = {0, 65, 255};
    uint8_t xs[6];
    unsigned calls = 0;
    unsigned strings = 1;
    for (size_t n = 0; n <= 5; ++n, strings *= 3) {
        for (unsigned word = 0; word < strings; ++word) {
            unsigned code = word;
            for (size_t i = 0; i < n; ++i, code /= 3)
                xs[i] = alphabet[code % 3];
            for (unsigned c = 0; c < 256; ++c) {
                xs[n] = (uint8_t)c;
                const uint8_t *hit = memchr(xs, (int)c, n);
                size_t first = hit ? (size_t)(hit - xs) : n;
                if (a(xs, n, (uint8_t)c) != first || b(xs, n, (uint8_t)c) != first)
                    return 0;
                calls += 2;
            }
        }
    }
    return calls;
}

static unsigned long long offset(HMODULE dll, FARPROC p) {
    return (uintptr_t)p - (uintptr_t)dll;
}

int main(int argc, char **argv) {
    if (argc != 2)
        return 1;
    HMODULE dll = LoadLibraryA(argv[1]);
    if (!dll)
        return 2;
    FARPROC a = GetProcAddress(dll, "find_byte");
    FARPROC b = GetProcAddress(dll, "find_in_lanes");
    FARPROC x = GetProcAddress(dll, "direct");
    FARPROC y = GetProcAddress(dll, "separate");
    if (!a || !b || !x || !y)
        return 3;
    Question f = (Question)(void (*)(void))x;
    Question g = (Question)(void (*)(void))y;
    unsigned calls = trial((Search)(void (*)(void))a, (Search)(void (*)(void))b);
    printf("%llu %llu %llu %llu %d %d %d %u\n",
           offset(dll, a), offset(dll, b), offset(dll, x), offset(dll, y),
           a == b, f(), g(), calls);
    FreeLibrary(dll);
    return calls ? 0 : 4;
}
