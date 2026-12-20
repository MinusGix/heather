#ifndef K1_VALUE_ABI_H
#define K1_VALUE_ABI_H
/* Experimental K1. Caller supplies fresh slots, retained through result use.
 * On fault discard the result (including any output buffer contents) and reset the arena before reuse. */
#include <stdint.h>
#include <stddef.h>

typedef struct Slot Slot;
typedef struct Value Value;
typedef struct {
    Slot *slots;
    size_t remaining;
    enum { OK, NO_SPACE, OVERFLOW, BAD_VALUE, DEPTH_LIMIT } fault;
} Arena;
typedef Value (*Code)(Arena *, Slot *, unsigned);
enum Kind { UNIT, NAT, PAIR, DATA, CLOSURE, COREC, THUNK };
struct Value {
    enum Kind kind;
    uint64_t number; /* Nat or constructor tag */
    Slot *items;     /* fields or captured locals */
    size_t length;
    Code code;
};
struct Slot { Value value; Slot *outer; int recursive; };
#endif /* K1_VALUE_ABI_H */
