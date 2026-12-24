---
title: Settle the open questions about the relation library
status: open
labels: [stdlib,logic,semantics,ergonomics,design]
area: mathematics
created: 2026-08-26
updated: 2026-12-23
---

`lib/std/core/relation/core.hthr` has the relations a specification is written
with: `Compose`, `Converse`, `RelGraph`, `RelProduct`, `FrameFirst`,
`RelChoice`, `AnyOf`, `Havoc`, `MayRefines`, `MustRefines` and `Coverage`.
`transition.hthr` beside it has `StarN` and `Star`. The definitions work.
Some questions about them were left for the first real user, and are still
open.

**One shape or two.** `Compose`, `RelGraph` and `AnyOf` give back a relation,
so they can be composed again. `Converse`, `RelChoice` and `FrameFirst` take
their two ends in the same list, so a use inside another combinator needs a
`λ`:

```heather
Compose<A, A, B>(λ a b => RelId(a, b), R)
```

Try both in a few real statements, then make them the same or write down why
they differ.

**Which laws.** There are laws for composition and for inclusion. Missing:
`Converse(Converse(R)) = R`, the converse of a composition, framing keeps
inclusion, and composition over `RelChoice` and `AnyOf`. Add those that take
repeated work out of a real proof. The others can stay out.

**The name `MustRefines`.** It is inclusion the other way round: the program
gives every outcome that the specification asks for. In the literature "must"
also says that the program can't run forever or get stuck. Keep the name with
its limit stated, or call it something literal.

**`Star` shows the number of steps.** `Star(R, a, b)` is `∃ n, StarN(R, n, a, b)`,
so two proofs that the same state can be reached may differ. Decide whether a
version that hides the number is worth having beside it.

**`Coverage::Unsupported` gives no reason.** A model that doesn't cover an
instruction should perhaps say which one and why. An unsupported case must
never look like an outcome of the machine.

**Two sets of runs.** The x86 model (`lib/x86/Base/Lts.hthr`, translated from
Rattle) has its own `Steps`, `Lts::Reachable`, `Trace` and `Lts::Run`. They say
the same as `StarT` and `Star` in `lib/std/core/relation`, with no bridge
between them, so the simulation theorems of the library don't apply to the
machine. `ExecuteSteps` in `core.hthr` is a third such run. A few conversion
theorems would join them.

## Done when

Each question has an answer in the file's comments, and the change it asks for.

The text before the move to K1: `git show legacy-final-2026-12:issues/relation-combinator-shape.md`.
