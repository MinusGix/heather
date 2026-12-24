---
title: Infinite trees as small as their results, and a tail that is the tail
status: open
labels: [kernel, coinduction, codata, design, lost-in-cutover, ask-minus]
area: kernel
milestone: [none]
created: 2026-12-24
updated: 2026-12-24
---

The kernel's coinductive types can't say "one of several shapes, and the rest depends on which". So the library builds trees that may be infinite in a roundabout way, and two things that used to work don't.

**1. A tree can't be the result of a tree.** This is refused with "universe mismatch":

```heather
import std::core;
import std::num;
import std::codata::coitree::core;
fn nested(E: Events, t: CoTree<Nat>(E)) → CoTree<CoTree<Nat>(E)>(E) { CRet(E, t) }
```

`CoTree` is a pair of a type of states and a machine over it (`lib/std/codata/coitree/core.hthr`), and a type that contains a type lives one universe up. So a `CoTree<Nat>` can't be an answer or a command of another tree either: `Events::mk(CoTree<Nat>(E), …)` gives the same message. The same function for the finite `ITree` checks. In the old library `CoTree<R>(E)` was as small as `R`.

**2. Putting something in front of an infinite value changes the value.**

```heather
coinductive Stream(A: Sort) { head: A, tail: Stream(A) }
fn cons(n: Nat, s: Stream(Nat)) → Stream(Nat) {
    corec Stream Inl(n) {
        head => |x: Or<Nat, Stream(Nat)>| match x { Inl(n) => n, Inr(t) => t.head },
        tail => |x: Or<Nat, Stream(Nat)>| match x { Inl(_) => Inr(s), Inr(t) => Inr(t.tail) }
    }
}
theorem t(n: Nat, s: Stream(Nat)): cons(n, s).tail == s { Refl() }   // refused
```

The tail of `cons(n, s)` gives the same numbers as `s`, and `cons(n, s).tail.tail.head = s.tail.head` checks. But it is a new machine, not `s`. The old kernel allowed a step to end in a finished value ("a new state, or a tree that is there already"), so the tail was `s` itself, and `obs(tree(o)) = o` held by `Refl()`. The reason is written down in `docs/kernel/kernel-coinduction-design.md` §2.2.

## What the kernel would need

- For 1: a field whose type may mention the fields before it. Then a tree is `shape` and `next: Positions(shape) → Tree`. `docs/kernel/k1-spec.md` §3 leaves this open in its text ("earlier fields of `self`? Yes, … or restrict"). Both kernels have independent fields only (`CoIndDecl` in `crates/k1/src/nominal.rs`).
- For 2: a step for the type itself that returns either a state or a finished value.

Both change `crates/k1`, `crates/k1-arena`, `lib/k1` and the proofs in `lean/k1`. `docs/kernel/k1-metatheory.md` points out that independent fields have a very simple model, so the first question is what its proofs would need.

Without a kernel change there are two ways, and the same document tried both (§3) before the old kernel got its rule. A pair of a state type and a machine is what `CoTree` is today: it computes, and it is too large. A sequence of finite approximations is small, and its observations don't compute.

How such types are written is another question: [[codata-up-to-friends-round-2]].

## Done when

`nested` checks, and `cons(n, s).tail` is `s` by `Refl()`. Or a design note says why the kernel stays as it is, and `docs/kernel/k1-spec.md` says it plainly.
