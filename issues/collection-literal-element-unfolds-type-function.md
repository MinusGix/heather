---
title: A collection literal's element type unfolds a type function
status: closed
labels: [frontend,elaboration,inference]
area: language
created: 2026-12-19
updated: 2026-12-19
---

A list literal checked at a list of a type function's application lost the
application: its items were checked at the normal form instead. `Sem(A)` in
the x86-64 model is `fn Sem(A: Type) → Type { Sem_Env → Regs →
Prog<Pair<A, Regs>> }`, and at `List<Sem(Nat)>` the literal's element type was
computed by normalizing, which unfolds `Sem(Nat)` to the Π it stands for. An
item that finds its carrier from the type it is checked at then has none to
find:

```heather
fn one(n: Nat) → List<Sem(Nat)> { [Pointed::ret(n)] }
// error: the goal of `d` (`Pointed<M>`) needs the type constructor `M`,
//   which this call does not determine
```

`Cons(Pointed::ret(n), Nil)` at the same type was accepted, so the literal
alone was the odd one. Met in `Insn/General/StackInstr`'s `enter`
([[rattle-x86-model-adoption]]): `let own: List<Sem(MoveSource(n))> = if … {
Nil } else { [pure (.value frame)] }`.

Fixed in `check_collection_literal` (`crates/elab/src/inference.rs`): when
the expected type is an application, the element type is taken from its own
arguments, the last that converts with the computed element type, so it keeps
the expected type's spelling. A literal whose expected type is not an
application, or whose arguments are none of them the element, is checked as
before.

## Log

- 2026-12-19: Fixed: `check_collection_literal` takes the element type from the expected type's own arguments when one converts; lib/_tests/lang/type_function_carrier_tests.hthr (`one_runs`, `two_runs`).
