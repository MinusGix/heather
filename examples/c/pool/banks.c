/* A bounded allocator for clients with at most one outstanding request.
 * The two physical regions outlive all logical allocations. */
#include "banks.h"
#include <string.h>

struct banks storage;

void *bank_malloc(size_t n) {
    if (n == 0 || n > BANK_BYTES || storage.used != 0)
        return 0;
    storage.used = n;
    return storage.front;
}

void bank_free(void *p) {
    if (p != 0)
        storage.used = 0;
}

void *bank_realloc(void *p, size_t n) {
    if (p == 0)
        return bank_malloc(n);
    if (n == 0) {
        bank_free(p);
        return 0;
    }
    if (n > BANK_BYTES)
        return 0;
    size_t length = n < storage.used ? n : storage.used;
    void *out = storage.spare;
    memcpy(out, p, length);
    storage.spare = p;
    storage.front = out;
    storage.used = n;
    return out;
}

void *bank_calloc(size_t count, size_t size) {
    if (size == 0 || count > BANK_BYTES / size)
        return 0;
    size_t n = count * size;
    void *out = bank_malloc(n);
    if (out != 0)
        memset(out, 0, n);
    return out;
}
