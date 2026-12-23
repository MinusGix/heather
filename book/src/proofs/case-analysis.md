# Case analysis and calculation

> **Previous toolchain.** This page describes Heather before the K1 cutover
> (tag `legacy-final-2026-12`). Many forms, tactics and commands here do not
> work in the current checker. [Getting started](../getting-started.md) is current.

## `match` as elimination and induction

`match` eliminates an inductive value. For recursive types, a recursive
function or theorem obtains induction hypotheses through the same syntax; no
separate `induction` keyword exists.

```heather
theorem add_zero(n: Nat): add(n, 0) = n {
    match n {
        Zero => refl,
        Succ(k) => cong_succ(add_zero(k)),
    }
}
```

The expected goal is used to synthesize a dependent motive when possible. Add
`as λ z => T` when you need to state the motive explicitly.

## Statement-position `split`

Inside a block, `split` is a vertical spelling of the same match:

```heather
theorem choose(b: Bool): P(b) {
    split b;
    on False := false_case;
    on True := true_case;
}
```

The `on Constructor(...) := ...;` lines here are branches, not goal
discharges. They are parsed into one ordinary `match`. `split h : value;`
adds an equation binder just like the expression form.

## Decidable branching

```heather
if P {
    proof_when_P
} else {
    proof_when_not_P
}
```

This resolves `Decide<P>` and matches on its `Or<P, ¬P>` result. `if let`
performs positional pattern matching with an else branch. Neither construct
adds a kernel rule.

## Calculation

```heather
theorem half_gap(a, b, c: Nat, h: a = 2 * b, g: b < c): a < c + c {
    calc {
        a = 2 * b := h,
        = b + b := by ring,
        < c + c := by omega,
    }
}
```

The first step is a whole statement. Each later one starts with a relation and
continues from the end above. After `:=` comes any proof. The chain proves
what its relations give together, here `a < c + c`.

`_` stands for the end above, for relations without a symbol:

```heather
calc {
    ModEq(m, a, b) := hab,
    ModEq(m, _, c) := hbc,
}
```

An instance of `Trans` says what two steps give. The
[design](../../../docs/tactics/calc-design.md) shows how to declare one, and
which chains are refused.

## Finite exhaustive goals

```heather
split_all;
all_goals { refl }
```

This pair case-splits every local whose type is a finite, non-recursive,
non-indexed inductive, then checks the same body independently at every leaf.
Recursive and indexed locals are left alone. The generated tree is ordinary
nested `match` syntax after elaboration.
