---
title: A record under an owner's path cannot be declared before the owner that is built from it
status: open
labels: [frontend,elaboration,modules,records]
area: language
created: 2026-12-19
updated: 2026-12-19
---

A record in a type's namespace must come after the type, so a type built
from it cannot be declared:

```
record Sem::Env { n: Nat }
fn Sem(A: Type) → Type { Sem::Env → A }
```

```
error[elab/unclassified]: cyclic dependency between declarations: `Sem::Env` -> `Sem` -> `Sem::Env`
error[elab/unclassified]: `Sem` is not a type in scope, so `Sem::Env` attaches to nothing —
a record in a type's namespace is `record <Type>::Env(…)`, and the type must be declared
(or be a kernel type) before it
```

The name `Sem::Env` only says where the record is found; `Sem`'s
definition uses the record, and not the other way round. Lean writes
exactly this (`structure Sem.Env` and then `def Sem (α) := Sem.Env → …`).

The same holds, more strongly, for an inductive, which cannot be declared
under an owner at all ([[inductive-not-declarable-under-owner-path]]).

## Why it matters

The monad of Rattle's x86-64 model ([[rattle-x86-model-adoption]]) is the
case above: what is fixed during an instruction is `Sem.Env`, and `Sem` is
a function from it.

## What is wanted

A declaration under an owner's path depends on the owner only where its
own body mentions it. `record Sem::Env` ahead of `Sem` is then two
declarations in order.

## Until then

The importer names such a type `Owner_Name` (`Sem_Env`) under
`// workaround: [[type-under-owner-declared-later]]`.
