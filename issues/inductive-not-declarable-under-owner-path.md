---
title: An inductive type cannot be declared under an owner's name, though a record can
status: open
labels: [frontend,syntax,modules]
area: language
created: 2026-12-18
updated: 2026-12-18
---

A record may be declared under another declaration's name; an inductive
type may not.

```heather
record Box { n: Nat }
record Box::Lid { m: Nat }            // accepted; `Box::Lid(m := 3)` and `b.m` work
inductive Box::Kind { Small, Large }
```

```
error[parse/syntax]: parse error: `Box::Kind` is a qualified name, which can only refer to something declared elsewhere — it cannot be inductive name
```

(`heather check --limits dev -L lib`, 2026-12-18. The message also wants an
article: "cannot be an inductive's name".)

## Why it matters

Rattle's x86-64 model ([[rattle-x86-model-adoption]]) names types under the
type they belong to: `Lts.Reachable`, `Lts.Run`, `Prog.Below`,
`Insn.ControlKind`, `Machine.EqUpToRest`. Counting only those declared with
a dotted name, and not those inside a `namespace`, eight are inductive and
ten are structures. The copy keeps the source's names so that a reader can
lay the two side by side. `Lts.Run` is a structure and is `Lts::Run` in the copy;
`Lts.Reachable` is inductive and had to become a top-level `Reachable` of
its module (`lib/x86/base/lts.hthr`, marked).

## Acceptance

- `inductive Owner::Name { … }` declares, with or without parameters and an
  index, wherever `record Owner::Name` does, and its constructors resolve as
  a top-level inductive's do.
- The marked site in `lib/x86/base/lts.hthr` takes the source's name.

## Not established

Whether an owner that is a `fn` naming a type (`fn Lts(L, S: Type) → Type<1>`)
behaves in every respect as an owner that is a type: `record Lts::Run` under
it is accepted and used with its type arguments written.

## Log

- 2026-12-18: Filed while copying `X86/Base` for [[rattle-x86-model-adoption]]; that issue is degraded by this one. The spelling the copy uses instead is marked in `lib/x86/base` with a `// workaround:` line naming this issue.
