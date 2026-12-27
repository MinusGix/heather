---
title: `designation *` takes `A * B` away from a function that is written `*`
status: closed
labels: [operators]
area: language
milestone: [math-finite]
created: 2026-12-24
updated: 2026-12-27
---

```heather
import std::core;
import std::linear;

class Mul<A> { mul: A → A → A }

designation * := Mul::mul;

theorem t(A, B: Matrix<ℕ, 2, 2>): A * B ≈ A * B { (Matrix::setoid).refl(_) }
```

> error: there is no instance of `Mul<Matrix(2, 2, Nat)>`

Without the line `designation * := Mul::mul;` it checks, since `Matrix::mul` is declared with `as *` and comes before a class
([rules](../docs/language/class-notation-design.md), "Two types"). With `class Mul<A> { mul as *: A → A → A }` it checks too. So only the older directive is in the way.

`lib/x86/Init/Basic.hthr` has this directive, so a file that imports a theorem about machine code can't write `A * B` for matrices. I met it in
[compiled.hthr](../bench/programs/matmul/compiled.hthr), which says that the machine code of `matmul_32` computes `a.matrix * b.matrix`.

**Done when** the example checks, and `compiled.hthr` writes `*`. Either the function comes before a linked operator too, or `lib/x86` says `mul as *`.

**Closed 2026-12-27:** All 13 `designation`s were removed from `lib/x86/Init/Basic.hthr` (adopting `std`'s `Operator::*` directly), and `bench/programs/matmul/compiled.hthr` now writes `a.matrix * b.matrix`.
