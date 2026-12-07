---
title: classes: out parameters (functional dependencies) for multi-parameter typeclasses and receiver dispatch
status: closed
labels: [classes,elab,ergonomics,feature]
area: language
created: 2026-12-06
updated: 2026-12-07
---

Collection typeclasses in `lib/std/data/collection_api.hthr` naturally take
multiple parameters where the container `C` uniquely determines the remaining
parameters:

```heather
class Member<C, out E> { Mem: C → E → Type }
class HasKey<C, out K> { Has: C → K → Type }
class Lookup<C, out K, out V> extends HasKey<C, K> { ... }
class HandleAlloc<C, out H, out V> extends Lookup<C, H, V> { ... }
class SeqRead<C, out V> extends Len<C> { ... }
class OrderedSeq<C, out E> extends SeqRead<C, E> { ... }
class MinQueue<C, out E> extends Member<C, E>, Len<C> { ... }
```

Today, without `out` parameters, two ergonomic gaps show up everywhere:

1. **Instance search refuses to run when an output parameter is a metavariable.**
   In `lib/_tests/std/data/core_structures_tests.hthr`:
   ```heather
   HandleAlloc::alloc_two_first(s, a, b, ok := ok)
   ```
   Here `s: SlotMap<Nat>` and `a, b: Nat` pin `C = SlotMap<Nat>` and `V = Nat`,
   leaving `H = ?H`. Because `?H` is unsolved, the resolver refuses to search
   `HandleAlloc<SlotMap<Nat>, ?H, Nat>`, forcing explicit
   `HandleAlloc::alloc_two_first<SlotMap<Nat>, SlotKey, Nat>(...)` even though
   `SlotMap<V>` uniquely determines `H = SlotKey`.
2. **Receiver dispatch refuses multi-parameter classes even when `C` is the only input.**
   Calling `m.set(k, v)`, `m.remove(k)`, `s.alloc(v)`, or `r.pop_front()` through
   a multi-parameter class fails receiver dispatch because receiver dispatch only
   triggers on 1-parameter classes (`docs/language/classes/traits-receiver-dispatch-design.md`).

## Fundamental rule (Lean 4 `outParam` / Haskell functional dependency)

Allow marking class type parameters as `out`:
- **Search trigger:** Instance search may run as soon as all *input* (non-`out`)
  parameters are determined; `out` parameters may remain metavariables and are
  unified from the matched instance.
- **Coherence:** Two instances of a class with `out` parameters may not overlap
  on their input parameters with different outputs.
- **Receiver dispatch:** A class whose *only* input parameter is the receiver
  carrier `C` (with any number of `out` parameters) participates in receiver
  dispatch just like a 1-parameter class.
- Unlike associated type fields (`Key: Type`), `out` parameters keep classes at
  `Type 0` and keep constrained signatures like `Lookup<C, K, Nat>` natural.

## Done when

- `out` parameter syntax is accepted on `class` declarations and enforced at
  instance coherence checking.
- `HandleAlloc::alloc_two_first(s, a, b, ok := ok)` infers `H = SlotKey` with
  no explicit type arguments.
- Receiver dispatch resolves `m.remove(k)`, `s.alloc(v)`, `r.pop_front()`, and
  `sv.lower_bound(x)` on `out`-parameterized classes from the receiver alone.

## Log

- 2026-12-07: Built. `class C<A, out B>` parses (contextual `out`, refused on the carrier, on records, and on kinded/indexed classes) and is stored in `ClassInfo::outs` (module image format bumped). A solver goal blocked only on its `out` arguments learns them from a scope binder or the one instance whose conclusion meets the partially known goal (`Dictionaries::fill_out_params`, `AppUnify::conclusion_against_partial`), then resolves as usual (traits-layer2-design §4 amendment). Coherence: the head key already refuses two instances at one input; new are the coverage check and agreement with an ancestor's instance through `extends` (`Classes::check_out_coherence`, layer2 §5 amendment). Receiver dispatch reads a multi-parameter goal by partial unification (so inline carriers such as `SlotMap<V>` dispatch), consults `:= infer` binders, and a carrier-only-input class is a candidate beside one-parameter classes (rule 3) but yields to a non-class reading — racing under rule 2 broke every `m.Has(k)` on `AssocMap`, whose `requires`-carrying instances the coincidence step does not read through (receiver-dispatch-design §2.1 amendment, §8). `collection_api` marks its `out` parameters; `HandleAlloc::alloc_two_first(s, a, b, ok := ok)` and `sv_generic_lb_le(s, x)` need no type arguments; generic `m.remove(k)`, `m.set(k, v)`, `s.alloc(v)`, `r.pop_front(ne)`, `s.lower_bound(x)` dispatch through the class (`collection_api_tests`), and `List`'s `xs.pop_front(ne)` reaches `QueuePop`. Tests: `lib/_tests/lang/class_out_params_tests.hthr`. Residue in layer2 §10: liberal coverage, non-bare written inputs, upcast answers to a blocked goal.
