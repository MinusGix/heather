#ifndef C_EXAMPLE_BANKS_H
#define C_EXAMPLE_BANKS_H

#include <stddef.h>

/* A single-threaded owner lends two disjoint, malloc-aligned blocks
 * before installing these four hooks. It keeps them until every live
 * allocation has been returned and the hooks have been uninstalled. */
#define BANK_BYTES 256

struct banks {
    size_t used;
    void *front;
    void *spare;
};

extern struct banks storage;
void *bank_malloc(size_t n);
void *bank_realloc(void *p, size_t n);
void bank_free(void *p);
void *bank_calloc(size_t count, size_t size);

#endif
