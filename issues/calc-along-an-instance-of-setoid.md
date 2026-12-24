---
title: calc along ≈ fails for a type with its own Setoid instance
status: closed
labels: [tactics,calc,setoids]
area: tactics
milestone: [math-finite]
created: 2026-12-24
updated: 2026-12-24
---

`calc` doesn't chain `≈` for a type whose `Setoid` is an instance of its own:

```heather
import std::algebra::ring::classes;

struct Box<K> { entry: ℕ → K }

inst fn Box::setoid<K: Setoid> → Setoid<Box<K>> {
    Setoid {
        same: λ A B => ∀ i: ℕ, A.entry(i) ≈ B.entry(i),
        refl: λ A i => K.refl(_),
        symm: λ A B h i => K.symm(h(i)),
        trans: λ A B C h g i => K.trans(h(i), g(i)),
    }
}

theorem t<K: Setoid>(A, B, C: Box<K>, h: A ≈ B, g: B ≈ C): A ≈ C { calc { A ≈ B := h, ≈ C := g } }
```

> calc can't join these steps … there is no instance of Trans<Box<K>>(Box::setoid<K>.same, Box::setoid<K>.same, _)

For an unknown `K: Setoid` it works. The search has to find `K := Box::setoid<K>` in `Setoid::equivalence<K: Setoid> → Equivalence<K>(K.same)`, and
the relation it starts from is already `Box::setoid<K>.same`, which computes to a `λ`. With a second instance it checks:

```heather
inst fn Box::equivalence<K: Setoid> → Equivalence<Box<K>>((Box::setoid<K>).same) { Setoid::equivalence<Box<K>> }
```

Nobody should have to write that. It hits every such type: `Matrix` in `lib/std/linear`, where `dot_transpose` chains single entries instead, and functions compared at each point.

## Done when

The example checks without the second instance, and a chain of `A ≈ B ≈ C` with matrices of size `m × n` too.

## Done

2026-12-24: where the search finds no `Trans` or `Symmetric`, `calc` asks for the `Setoid` of the type, as `rw` does. If its `≈` is the one of the steps, its `trans` and `symm`
join them (`of_setoid` in `crates/elab-v2-arena/src/tactics/calc.rs`). The tests are in `crates/k1-cli/tests/matrices.rs`, with matrices of different sizes.

On the way: `by rw(h)` in a file that imports a law with `register rw` said that there is none. Those laws were only loaded for `rw(h);` with a rest.
