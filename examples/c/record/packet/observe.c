/* Run the actual exported function, including at unsigned wraparound.
 * Use only with the packet example's own trusted, locally built libraries.
 */
#include <limits.h>
#include <stddef.h>
#include <stdio.h>
#include <string.h>
#ifdef _WIN32
# include <windows.h>
typedef HMODULE Module;
#else
# include <dlfcn.h>
typedef void *Module;
#endif

struct Packet {
    unsigned int kind;
    unsigned long length;
    void *data;
};

typedef void (*Deliver)(unsigned int, unsigned long, struct Packet *, void *);

static Deliver load(const char *path, Module *library) {
    Deliver deliver;
#ifdef _WIN32
    *library = LoadLibraryA(path);
    FARPROC entry = *library ? GetProcAddress(*library, "deliver") : NULL;
#else
    *library = dlopen(path, RTLD_NOW | RTLD_LOCAL);
    void *entry = *library ? dlsym(*library, "deliver") : NULL;
#endif
    if (!entry)
        return NULL;
    _Static_assert(sizeof(deliver) == sizeof(entry), "wrong pointer representation");
    memcpy(&deliver, &entry, sizeof(deliver));
    return deliver;
}

static int sample(Deliver deliver) {
    unsigned char token = 42;
    struct Packet slots[3] = {
        {1, 2, &token}, {0, 0, NULL}, {3, 4, &slots[0]}
    };
    struct Packet *p = &slots[1];
    void *values[] = {NULL, &token, p, &slots[0]};
    unsigned int kinds[] = {0, 1, 0x80000000u, UINT_MAX};
    unsigned long high = sizeof(unsigned long) == 4 ? 0x80000000ul : 0xfffffffful;
    unsigned long lengths[] = {0, 1, high, ULONG_MAX / 2, ULONG_MAX - 1, ULONG_MAX};
    int count = 0;
    for (size_t i = 0; i < sizeof(kinds) / sizeof(*kinds); ++i)
        for (size_t j = 0; j < sizeof(lengths) / sizeof(*lengths); ++j)
            for (size_t k = 0; k < sizeof(values) / sizeof(*values); ++k) {
                p->kind = ~kinds[i];
                p->length = lengths[j] + 3ul;
                p->data = values[k] ? NULL : &token;
                deliver(kinds[i], lengths[j], p, values[k]);
                if (p->kind != kinds[i] || p->length != lengths[j] + 1ul || p->data != values[k])
                    return -1;
                if (slots[0].kind != 1 || slots[0].length != 2 || slots[0].data != &token ||
                    slots[2].kind != 3 || slots[2].length != 4 || slots[2].data != &slots[0] || token != 42)
                    return -1;
                ++count;
            }
    return count;
}

int main(int argc, char **argv) {
    if (argc < 2)
        return 2;
    int total = 0;
    for (int i = 1; i < argc; ++i) {
        Module library;
        Deliver deliver = load(argv[i], &library);
        if (!deliver) {
            fprintf(stderr, "could not load deliver from %s\n", argv[i]);
            return 2;
        }
        int n = sample(deliver);
        if (n < 0) {
            fprintf(stderr, "unexpected packet or neighbor after %s\n", argv[i]);
            return 1;
        }
        total += n;
#ifdef _WIN32
        if (!FreeLibrary(library))
            return 2;
#else
        if (dlclose(library))
            return 2;
#endif
    }
    printf("%d returns in %d libraries, %zu-bit length\n", total, argc - 1, sizeof(unsigned long) * CHAR_BIT);
    return 0;
}
