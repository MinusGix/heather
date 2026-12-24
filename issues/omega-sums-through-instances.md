---
title: `omega` refuses a + b when `+` comes from another module's instance
status: closed
labels: [tactics]
created: 2026-12-23
updated: 2026-12-24
---

In a module that imports `x86::Std::Nat`, `omega` refuses a sum of variables:

```
import x86::Std::Nat;
theorem t(a, b, c: Nat, x: a + b <= c): a <= c { by omega }
```

    omega: unsupported goal or hypothesis (expected linear Nat arithmetic)

`lib/x86/Std/Nat.hthr` has its own `instance Add<Nat>`, of the class in `lib/x86/Init/Basic.hthr` that
the translated files use for `+`. `omega` only knows the operations that it was told about, and doesn't
look through this instance to the addition below it. `a < 16 → a < 32` passes there, and so does the
theorem above without that import.

`by ground()` proves it, because it evaluates the instance first. `omega` could do the same with an
operator whose instance is known. It shouldn't unfold other definitions for this.

Found on 2026-12-23. The version before the x86 proofs behaves the same.

## Log

- 2026-12-24: Closed: done. `omega` reads a sum through any instance that computes to the one of `Nat`. Tried on 2026-12-24 with the current checker: a sum over `x86::Std::Nat` is proved. crates/elab-v2-arena/src/omega.rs
