---
title: A constructor's child argument is recognized only in the inline spelling
status: closed
labels: [frontend,elaboration,inference]
area: language
created: 2026-12-19
updated: 2026-12-19
---

A constructor in inference position whose type argument only a *child*
argument fixes was refused when that child's type came off a callee's
statement:

```heather
fn mk<T>(xs: List<T>) → List<T> { xs }

fn k1(b: Nat, xs: List<Option<Nat>>) → List<Option<Nat>> {
    let zs = Cons(Pointed::ret(b), mk(xs));   // refused
    zs
}
fn k2(b: Nat, xs: List<Option<Nat>>) → List<Option<Nat>> {
    let zs = Cons(Pointed::ret(b), xs);       // accepted
    zs
}
// error: the goal of `d` (`Pointed<M>`) needs the type constructor `M`,
//   which this call does not determine
```

`infer_ctor` (`crates/elab/src/constructor.rs`) recovers a parameter by
inferring a field whose type *is* the parameter (`head: A`); `Pointed::ret(b)`
cannot be inferred alone, so its error is kept, and `ctor_from_child` takes
the instance whole from the child (`tail: List<A>`), whose type is the family
itself. It asked `tag_of` which family that is, and `tag_of` reads only the
inline encodings (`Wf`, `Σ`, `M`). A parameter's type is inline, but a
callee's result type is respelled `El(app(List#tycode_fn^δ; ā))`
(docs/inductives/per-instantiation-type-codes-design.md §4.2), so the child
was not recognized and the kept error was reported. Any call result (`map`,
a list function, a projection) had the same effect, whatever the element
type: the refusal named the head argument, never the child.

Met in `Insn/General/StackInstr`'s `enter` ([[rattle-x86-model-adoption]]):
`pushFrame(size, Cons(Pointed::ret(MoveSource_Value(caller)), outer) ++ own,
…)` with `outer = early.map(…)`.

Fixed in `ctor_from_child`: the child's type is read through
`unspell_here`, the registry's inline copy, as the other structural readers in
`host.rs` already do, before its tag is read. The indexed-family branches
read the family through `iwf_of_at` / `indexed_of_at` and are not changed.

## Log

- 2026-12-19: Fixed: `ctor_from_child` reads the child's type through `unspell_here` before its tag; lib/_tests/lang/type_function_carrier_tests.hthr (`pushed_runs`, `pushed_mapped_runs`, `some_front`).
