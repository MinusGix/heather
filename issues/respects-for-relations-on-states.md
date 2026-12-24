---
title: Prove by itself that a program can't tell two states with the same values apart
status: open
labels: [setoids,proofs,metaprogramming]
area: tactics
milestone: [none]
created: 2026-12-24
updated: 2026-12-24
---

A state is often a pair of functions: which value each register holds, and what lies at each place. Two states can hold the same values
everywhere and still not be provably equal, since Heather doesn't assume that functions with the same values are equal. So each
program needs a proof that it goes on in the same way from both. Nothing in that proof is about the program.

## Example

`examples/compiler-sketch/references/alike.hthr`, at `d0db5fc58`. It has 312 lines. About 20 are about something else (`none_again`), and the rest follows
the definitions line by line:

```heather
struct Alike(s, t: State) {
    regs_: (r: Nat) → s.regs(r) == t.regs(r),
    tree_: (c: Path()) → s.tree(c) == t.tree(c)
}

theorem op_alike(o: Op): (s, t: State) → Alike(s, t) → (u: State) → Does(o, s, u) → Exists<State>(|v| Pair<Does(o, t, v), Alike(u, v)>)
```

One theorem of this shape is needed for each definition on the way: the twelve ways in which an operation can run, code with branches, blocks and
loops, entering and leaving a routine, and running it. The client is one theorem (`lent_or_copied` in `reads.hthr`: a function that is lent `&x`
does the same with a copy of `x`).

## It doesn't follow from the type

One would like to say: whatever takes a `State` can't tell `s` from `t`. As one theorem for all such functions this is false, or
rather, it is the missing axiom itself. "Is equal to `f`" is such a function too:

```heather
theorem too_much(all: (A, B: Type) → (P: (A → B) → Sort) → (f, g: A → B) → ((x: A) → f(x) == g(x)) → P(f) → P(g),
                 A, B: Type, f, g: A → B, h: (x: A) → f(x) == g(x)): f == g {
    all(A, B, |k| f == k, f, g, h, Refl())
}
```

So it has to come from the *definition*, one at a time, and some definitions have to be refused: those that compare two states by `==`.
`Does` is almost one of them. Its cases end in `Does(…, s, State::mk(set(s.regs, d, v), s.tree))`, which fixes the state at the end up to `==`. From
`t` one ends in another state, which only has the same values. That is why the theorem says `Exists … Alike(u, v)` and not `Does(o, t, u)`.

## What a feature could look like

```heather
generate respects(Does, along: Alike);
generate respects(Runs, along: Alike);
```

[[setoid-auto-lifting]] wants `generate respects(f)` for functions into data. This is the same generator for three more shapes:

- **A relation between a state before and one after,** with the statement above: equal values before, so a run from the other state too,
  and equal values after.
- **An inductive relation** such as `Does`. The proof is by cases. For each case it builds the same case from the other state,
  and each assumption `s.regs(r) == v` is carried over by `regs_`.
- **A `Sort` made by recursion on something else** (`Runs`, by recursion on the code), where `with (ih)` gives the claim for the parts.

A definition with a parameter, like the language `L` that `Runs` takes, needs the same claim for the parameter as an assumption
(`Alike_steps`). When a step fails, the message should name the line in the definition that can tell the two states apart.

## Other ways, and why not

- **Function extensionality.** Then `s == t`, and `alike.hthr` is gone. The trade-off is on record in [[interval-paths-for-funext]], and says to wait for
  a client that has no way around it. This one has a way, it is only long.
- **States as data,** for example a table in a form that is the same for equal contents. Then `==` is enough, but only if every operation keeps that form,
  and `regs` for all numbers, or a tree given by a function, isn't such a table. For a compiler's own tables it is often the better choice.

## Accepted when

`alike.hthr` is replaced by the `generate` lines and `none_again`, `reads.hthr` checks unchanged, and a relation that asks `s == s0` is refused with a message
that names it.
