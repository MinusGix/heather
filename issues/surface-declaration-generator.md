---
title: Random declarations to test the elaborator
status: open
labels: [elaboration,testing,inductives]
area: infrastructure
created: 2026-07-26
updated: 2026-12-24
milestone: [none]
---

The parser, the storage and the two kernels are tested with random input (`crates/syntax-v2/tests/fuzz.rs`,
`crates/k1-store/tests/fuzz.rs`, `crates/k1-corpus/tests/damage.rs`). The elaborator isn't: each of its tests is a
program that somebody thought of. If it translates a declaration to the wrong statement, the kernel accepts it
all the same, since the wrong statement is well typed.

That happened in the old elaborator. It shifted type parameters wrongly in a constructor's fields, and nothing noticed, because
seeing it took three things at once: a declaration with a parameter, used at a type that depends on the context, after
an earlier field. In today's syntax:

```heather
inductive Pair2<A: Type> { mk(n: Nat, x: A, p: x = x) }
fn use_it(k: Nat, h: k = k) -> Pair2<(k = k)> { mk(k, h, Refl()) }
```

## Wanted

A generator of declarations and uses: up to three constructors with up to three fields; types of fields from `Nat`,
parameters, earlier declarations and equations about earlier fields; parameters used at closed types and
at types with variables; recursive and nested fields; indices; records.

What must hold for each, from strongest to weakest:

1. Build a value and take it apart with `match` and with each projection: the parts come back, by `Refl()`.
2. Replacing a parameter by a type before or after elaboration gives the same term.
3. Renaming variables and adding an unused one changes nothing.
4. Both kernels accept the result.

Keep the seed when it fails, and print the source, never the term: large terms have filled the memory before.
The seeded generators in `crates/k1-corpus/tests/damage.rs` show the style.
See also `docs/testing-generated-terms.md`.

The text before the move to K1: `git show legacy-final-2026-12:issues/surface-declaration-generator.md`.
