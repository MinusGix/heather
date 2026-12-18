---
title: "An equality test `j == k` at a type variable with DecEq has no decision"
status: open
labels: [frontend,elaboration,classes,ergonomics]
area: language
created: 2026-12-18
updated: 2026-12-18
---

At a type variable with `DecEq`, `j == k` is not read as a `Bool`.

```heather
import bool;
import nat;

fn same<K: DecEq>(j: K, k: K) → Bool { j == k }
```

```
error[elab/unclassified]: this is a proposition, but a `Bool` is expected here, and it has no `Decide` instance to read its decision as one
```

`fn same<K: DecEq>(j: K, k: K) → Bool { K.eq_bit(j, k) }` is accepted, and
so is `j == k` at `Nat`. (`heather check --limits dev -L lib`, 2026-12-18.)

The class constraint in scope is exactly the decision asked for, so the
comparison should read as `K.eq_bit(j, k)`. The error also has no code of
its own (`elab/unclassified`).

## Why it matters

Generic code over a key type is where the difference shows. Rattle's x86-64
model ([[rattle-x86-model-adoption]]) writes `if j == k then a else t.get j`
in `Table.set` over any key with decidable equality, and every register
file and memory is such a table. The copy writes `K.eq_bit(j, k)`
(`lib/x86/base/table.hthr`, `lib/x86/base/prelude.hthr`); the spelling is
honest but is not the source's, and a reader comparing the two meets it in
the first file.

## Acceptance

- `j == k` and `j != k` in a `Bool` position at `K: DecEq` elaborate to the
  class's decision, and reduce as `K.eq_bit(j, k)` does once `K` is known.
- The refusal, where there really is no decision, has a diagnostic code.
- `Table::set` and `List::contains` in `lib/x86/base` are written with `==`.

## Not established

Whether the same holds for `<` and `<=` at a type variable with an order
class; the copy has not needed it.

## Log

- 2026-12-18: Filed while copying `X86/Base` for [[rattle-x86-model-adoption]]; that issue is degraded by this one. The spelling the copy uses instead is marked in `lib/x86/base` with a `// workaround:` line naming this issue.
