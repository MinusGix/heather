---
title: Instantiate the K0.5 memory and Linux law records for the concrete x86 memory
status: open
labels: [kernel,k0,native,claims]
area: kernel
milestone: [none]
created: 2026-12-16
updated: 2026-12-16
---

Found by the 2026-12-16 trust audit (`docs/kernel/trust-audit-2026-12.md`, finding 3).

## Problem

The K0.5 machine-code theorems are parametric in a memory type `M` and take
records of laws about it: `FlatHeap` (`lib/c0/c0_high_hoare.hthr`),
`LinuxByteStoreLaws` and `BssInitial` (`lib/c0/k0_5_start_helpers.hthr`).
Nothing in `lib/` constructs any of the three, and the start theorems are
never applied. There is no evidence that the hypotheses are jointly
satisfiable.

One law looks too strong as stated:

```
read_byte_store_disjoint: (m: M) → (a, b: BitVec(64)) → (v: BitVec(64)) →
    SpanDisjoint(a.toNat(), 8, b.toNat(), 1) →
    site.data.read(stack.writes.store(m, a, word_bytes(v)), b) = site.data.read(m, b)
```

`SpanDisjoint` compares intervals of naturals. For `a` within 8 of `2^64` the
interval `[a, a + 8)` does not wrap and the store's bytes do, so the law is
false of a memory whose store wraps. `read_word_store_disjoint`,
`stack_above_of_disjoint` and `resident_store_disjoint` have the same shape.

## Done when

- `FlatHeap`, `LinuxByteStoreLaws` and `BssInitial` have instances for the
  concrete `X86Profile` memory (`lib/std/os/linux/linux_x86_64_byte_memory.hthr`),
  or the laws that are false of it carry the side condition that makes them
  true and their users are repaired.
- `k0_5_start_strict_sound` is applied once to that instance.
