# Building a C-callable object

Save the following module as `sum.hthr`.

```text
inductive List<A> { Nil, Cons(head: A, tail: List<A>) }
fn add(a, b: Nat) -> Nat { match a { Zero => b, Succ(_, ih) => Succ(ih) } }
fn sum_u64(xs: List<Nat>) -> Nat {
    match xs { Nil => 0, Cons(x, tail) => add(x, sum_u64(tail)) }
}
```

```sh
heather-k1 build sum.hthr --export sum_u64 --obj sum.o --header sum.h --emit-c sum.c
cc caller.c sum.o -o caller
```

The header and C source outputs are optional. The object uses the host
`cc` or `gcc` calling convention. Use `--root <dir>` to set the import root.
The compiler stages all files before replacing each destination atomically.

```c
#include "sum.h"
int main(void) {
    const uint64_t xs[] = {10, 20, 12};
    return sum_u64(xs, 3) != 42;
}
```

Export one closed function with a valid C name. The CLI maps Nat to
`uint64_t`, two-constructor nullary enums to `bool` (first constructor false),
and the list layout above specialized to Nat to a pointer and element count.
Supply valid, aligned storage for the entire count. A null pointer requires
a zero count. List results append `uint64_t *out, size_t capacity` and return
the number of elements written as `size_t`.

CLI exports trap on invalid spans, insufficient capacity, arithmetic overflow,
or resource exhaustion. Simple scalar operations and recognized list length
and sum folds run directly. Other programs use a private 4096-slot arena,
including two slots per input list element plus call and fold storage.
For recoverable faults and custom storage, use the Rust codegen API with
`ExportSpec::arena` set to true.
