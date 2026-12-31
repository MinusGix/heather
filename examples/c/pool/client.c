/* Only these wrapper calls run while the bounded allocator is installed.
 * A new allocation may reuse the same address. Never test an expired
 * allocation's pointer, even for equality. */
#include "uv-common.h"
#include "banks.h"
#include <errno.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>

_Static_assert(sizeof(size_t) == 8, "expected 64-bit requests");
_Static_assert(sizeof(struct banks) == 24 && _Alignof(struct banks) == 8 &&
               offsetof(struct banks, used) == 0 && offsetof(struct banks, front) == 8 &&
               offsetof(struct banks, spare) == 16, "unexpected layout");

static unsigned cases, kept, lost, moved, empty, copied, zeroed;

static void check(int ok) {
    if (!ok)
        abort();
}

static unsigned char sample(size_t n, size_t i) {
    return (unsigned char) (n * 73 + i * 53 + 1);
}

static void trial(int discard, size_t old, size_t n) {
    unsigned char *p = uv__malloc(old);
    void *spare = storage.spare;
    check(storage.used == old && ((!old && !p) || (old && p == storage.front)));
    if (old)
        check(uv__malloc(1) == NULL && storage.used == old);
    for (size_t i = 0; i < old; ++i)
        p[i] = sample(old, i);

    errno = ERANGE;
    unsigned char *q = discard ? uv__reallocf(p, n) : uv__realloc(p, n);
    check(errno == ERANGE);
    if (n != 0 && n <= BANK_BYTES) {
        check(q != NULL && q == storage.front && storage.used == n);
        check(old ? q == spare : spare == storage.spare);
        for (size_t i = 0; i < n && i < old; ++i) {
            check(q[i] == sample(old, i));
            ++copied;
        }
        ++moved;
        uv__free(q);
    } else if (n > BANK_BYTES && old && !discard) {
        check(!q && storage.used == old && storage.spare == spare);
        for (size_t i = 0; i < old; ++i)
            check(p[i] == sample(old, i));
        check(uv__malloc(1) == NULL);
        ++kept;
        uv__free(p);
    } else {
        check(!q && !storage.used && storage.spare == spare);
        if (n && old)
            ++lost;
        else
            ++empty;
    }
    check(!storage.used && errno == ERANGE);
    /* Even a zero request or an oversized reallocf must leave room. */
    q = uv__malloc(BANK_BYTES);
    check(q && q == storage.front && storage.used == BANK_BYTES);
    uv__free(NULL);
    check(storage.used == BANK_BYTES);
    uv__free(q);
    check(!storage.used);
    ++cases;
}

static void product(size_t count, size_t size) {
    unsigned char *q = uv__calloc(count, size);
    if (size && count && count <= BANK_BYTES / size) {
        check(q && q == storage.front && storage.used == count * size);
        for (size_t i = 0; i < count * size; ++i)
            check(q[i] == 0);
        ++zeroed;
        uv__free(q);
    } else {
        check(!q && !storage.used);
    }
}

int main(void) {
    void *a = malloc(BANK_BYTES);
    void *b = malloc(BANK_BYTES);
    check(a && b && a != b);
    storage.front = a;
    storage.spare = b;
    check(!uv_replace_allocator(bank_malloc, bank_realloc, bank_calloc, bank_free));
    for (int discard = 0; discard <= 1; ++discard)
        for (size_t old = 0; old <= BANK_BYTES; ++old) {
            for (size_t n = 0; n <= BANK_BYTES + 1; ++n)
                trial(discard, old, n);
            trial(discard, old, SIZE_MAX / 2 + 1);
            trial(discard, old, SIZE_MAX);
        }
    check(!uv__malloc(BANK_BYTES + 1) && !uv__malloc(SIZE_MAX));
    for (size_t count = 0; count <= BANK_BYTES + 1; ++count)
        for (size_t size = 0; size <= BANK_BYTES + 1; ++size)
            product(count, size);
    product(SIZE_MAX / 2 + 1, 2);
    product(2, SIZE_MAX / 2 + 1);
    product(SIZE_MAX, SIZE_MAX);
    check(!storage.used);
    check(!uv_replace_allocator(malloc, realloc, calloc, free));
    free(b);
    free(a);
    printf("%u cases, %u succeeded, %u bytes, %u kept, %u released, %u empty, %u zeroed\n",
           cases, moved, copied, kept, lost, empty, zeroed);
    return 0;
}
