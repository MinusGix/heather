---
title: Two types in one module cannot share a constructor name
status: open
labels: [frontend,elaboration,inductives,modules]
area: language
created: 2026-12-18
updated: 2026-12-18
---

Two inductives declared in one module cannot both have a constructor named
`B16`. The second declaration is refused:

```
inductive Size { B8, B16, B32, B64 }
inductive Size16Up { B16, B32, B64 }
```

```
error[elab/unclassified]: `B16` is already a constructor of `Size`
```

The refusal is deliberate (`crates/elab/src/inductive.rs`, beside the
constructor table: "Within one module a constructor name still belongs to
one type"), and the table is keyed by `(module, name)`. Across modules the
same name is already fine: a use is settled by uniqueness, by `Type::Ctor`,
by the expected type, or by the scrutinee of a `match`.

## Why it matters

The x86-64 model being copied from Rattle
([[rattle-x86-model-adoption]], `docs/surveys/rattle-x86-model-survey.md`)
is written in Lean, where each type's constructors live in the type's own
namespace, and it leans on that for exactly the kind of fact a machine
model is made of: a narrower type that names some of the same cases as a
wider one. Measured over the model's definitions at the commit surveyed:

- the processor model: 71 of 356 inductives, in 18 files, reuse 165
  constructor names of an earlier type in the same file. `Size16Up`
  (`b16 | b32 | b64`), `Size32Up`, `Size32Down`, `Size16Down` and
  `Size16To32` all reuse the names of `Size`; `Lts.Trace` reuses `nil` from
  `Steps`.
- the Linux process model: 5 inductives, in 3 files, reuse 8 names.

So a copy that keeps the model's names and its file layout cannot be
written. The choices today are to rename the constructors (the copy then
reads differently from its source at the most-used types in the model) or
to put each such type in a module of its own (the copy's layout then stops
matching its source). Neither is something a faithful copy should have to
choose.

It is not specific to this model. A width that some instruction takes, a
register class inside a wider class, an error type that is a subset of
another: the natural names coincide, and a reader expects `Size16Up::B16`
and `Size::B16` to be sayable side by side.

## What is wanted

A constructor name belongs to its type, in one module as across modules.
Where a bare use is ambiguous, the rules that already settle it between
modules apply: the expected type, the scrutinee, or the written
`Type::Ctor`. A bare ambiguous use with no expected type is an error that
names the candidates.

## Until then

The copy spells the later type's constructor `Type_Ctor`
(`Size16Up_B16`), each such declaration under a
`// workaround: [[constructor-names-shared-within-module]]` marker, so
that the spelling can be turned back by script (`Size16Up_B16` →
`Size16Up::B16` or bare `B16`) when this lands. `lib/x86/README.md`
records the rule.
