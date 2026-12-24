---
title: Trim System V shim prologue/epilogue for leaf linked owned fn exports
status: closed
labels: [native,ownership,linked,perf]
area: heather-in-heather
milestone: [nh-ownership]
created: 2026-12-13
updated: 2026-12-24
---

Every `compile-owned --asm` export in `crates/linked/generated/*.s` currently
emits a fixed System V shim that unconditionally:

1. pushes all 6 callee-saved registers (`rbp`, `rbx`, `r12`–`r15`),
2. loads `1048576` into `rax` and computes `rbp = rsp - 1048576` as the stack
   floor,
3. `call`s the entry label, and
4. pops all 6 callee-saved registers and `ret`s.

For small leaf routines with `guarded calls: none` that only touch caller-saved
registers (e.g., `sparse_has`, `sparse_insert`, `sparse_remove`,
`eytzinger_lower_bound`), the shim pays 6 pushes, 6 pops, an extra `call`/`ret`,
and a `movabs`+`sub` on every invocation even though the body never reads `rbp`
or clobbers any callee-saved register.

## Measurements

From `scripts/bench-native --ds ds/sparse/` (`crates/linked/benches/native/data_structures.rs`):

| Workload | Rust `-O3` | Linked Heather | Ratio vs Rust |
|---|---:|---:|---:|
| `mixed/256` | 1.34 ns | 4.37 ns | 3.25× |
| `churn/256` | 1.26 ns | 3.76 ns | 2.98× |
| `mixed/4096` | 1.49 ns | 6.79 ns | 4.55× |
| `churn/4096` | 1.32 ns | 5.50 ns | 4.15× |

On a ~1.3 ns O(1) kernel, the ~2.5 ns per-call shim overhead dominates the
runtime.

## Notes

- The shim sits outside the `EndToEnd` proof (it bridges System V ABI into the
  certified entry bytes).
- When `guarded calls: none`, `rbp` (stack floor) does not need to be set up if
  the entry never reads `rbp`, and only callee-saved registers actually written
  by the routine (or its callees) need to be saved/restored.
- When no callee-saved registers are saved and no stack arguments are shuffled,
  the symbol can fall directly into the entry bytes without an extra `call`/`ret`.

## Done when

- Leaf `owned fn` exports in `crates/linked/generated/*.s` save only clobbered
  callee-saved registers and skip unused stack-floor setup / extra `call` hops,
  passing `crates/cli/tests/native_linked.rs` and `crates/linked` tests.

## Log

- 2026-12-24: Closed: done. Small routines no longer save registers that they don't use. docs/native/compiler-design.md §10: the six registers that the caller wants back are not touched, so nothing is saved; lib/native/machine/called.hthr has the frame
