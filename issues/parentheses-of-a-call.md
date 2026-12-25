---
title: Nothing asks for the `()` of a function, or refuses that of a theorem
status: open
labels: [syntax,style]
area: language
created: 2026-12-24
updated: 2026-12-24
---

A function that is called has its `()`, also with nothing in it, and a theorem without arguments has none (Minus: "Proofs are effectively non-data/non-computed").
The [style guide](../docs/style-guide.md) says so, and the checker takes both for both:

```heather
fn seven() → ℕ { 7 }
theorem zero: 0 = 0 { Refl() }

theorem a: seven = 7 { Refl() }      // should be `seven()`
theorem b: 0 = 0 { zero() }          // should be `zero`
```

The same goes for what stands after a dot, `xs.len` and `hf.neg()`. Only `h.symm()` on an equation is refused, with the reason.

**`heather check` warns now** (2026-12-24), and so does the editor:

```text
warning: `nullable` is a function: write `r.nullable()`
warning: `two_positive` is a theorem, and a proof isn't computed: write `two_positive`
warning: `left` is a field: write `t.left`
warning: `Scope` is a value and takes nothing: write `Scope`
```

- What the declaration says counts. `fn start() → ℕ` is called `start()`, and `fn origin → Point` is a value, so `origin`. Types are values too: `Scope`, not `Scope()`.
- A function that still takes something isn't called, so nothing is said about `rows.all(T.row_is_right)`.
- `Refl()` stays as it is, since it is a constructor and not a theorem. Both ways are fine for constructors.
- Only the files that a check names have warnings, and it shows ten. They are kept with the results, so a file from the cache has them too.
- Goals print the `()` of a function that is declared with one.

`lib/` has 8,561 places: 799 calls without `()`, 411 theorems with one, and 7,351 values with one, most of them types in `lib/native` such as `Path()`. `scripts/respell` changes them ([the pass](../docs/library/spelling-pass.md)).

The warnings are through the full check of 2026-12-25. What waits is the pass. Minus decided question 435 on 2026-12-25: what is declared without `()` is a value, and used without it.

## Done when

The pass is through, and the warning is an error. `Wrong` in `crates/elab-v2-arena/src/brackets.rs` has the four cases.
