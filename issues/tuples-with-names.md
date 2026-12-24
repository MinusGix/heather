---
title: "`(out: a, errors: b)`, a tuple whose parts have names"
status: closed
labels: [syntax, ergonomics]
area: language
created: 2026-12-24
updated: 2026-12-24
milestone: [lang-sequencing]
---

Minus, 2026-12-24, about [the sketch of cat](../docs/library/cat-after.hthr): "the `was` inline named tuple syntax is mwah, beautiful tbh".

```heather
let was := (out: out.text, errors: errors.text);
let answer := cat(&mut disk, names, &mut out, &mut errors);

out.text = was.out ++ …
```

Today one writes a `let` for each, with names that have to differ from the variables (`shows`, `says`), or a struct for one use.

## What it means

- `(out: a, errors: b)` has the type `(out: Text, errors: Text)`. Two such types are the same if they have the same names and types in the same order.
- `was.out` takes a part. `let (out: o, errors: e) := was` and `let (o, e) := was` take it apart.
- **Underneath it is the pair** `(a, b)`, so everything that works for pairs works here, and nothing is declared. The names are known to the elaborator and shown in goals.
- As a result type: `fn split(xs) → (left: List<A>, right: List<A>)`. The old compiler had that ([[named-dependent-return-tuples]]).
- One part alone, `(out: a)`, isn't a tuple and is refused.

It should also be how a goal shows the variables of a loop, see [[proofs-that-follow-the-program]].

`f(a: x)` isn't a call with names: that is `f(a = x)`. So there is no second meaning to take care of.

## Done when

The three lines above check, a goal shows `was.out`, and the result type works.

## Log

- 2026-12-24: Done. All of the above works, and the state of a loop has the names of its variables, also after an `if` or a `match` that assigns several of them. Tests: `crates/k1-cli/tests/named.hthr` and `named.rs`. `cat_is_quiet` in [the sketch of cat](../examples/loops-sketch/cat.hthr) says `now.fine = true → now.errors = errors` where it said `now.snd.snd.snd = true → now.snd.snd.fst = errors`.
  - The names are in the type: `Pair::Named(names, A × B)`, which computes to `A × B`. So the kernels know nothing new, and names survive `let`, `match`, calls and imports.
  - A tuple without names fits where one with names is expected, and the other way round. With other names, or the same in another order, it is refused.
  - Two variables of one name: the later one has it. The other one is a part without a name, `now.fst`.
  - Not done: a value prints without names, `(0, (0, 7))`. `(x: A, y: B) → C` stays a function with two arguments, and `∀ (x: A, y: B), …` isn't read. `f(xs).left` needs `f` to give such a tuple, and a function that gives `A × B` still has `.fst`.
  - What a function leaves in its `&mut` parameters has no names yet: `one(disk, name, out, errors).snd.fst` is the disk. The parameters could give them.

## For a branch with proofs about loops

- `now.snd.fst` and `let (asked, (lo, hi)) := now;` still work. Only a proof that writes out the type of the state changes: `λ(then: Sigma(λ(_: F) => Sigma(λ(_: N) => N))) => … then.snd.fst …` is `λ(then: (before: F, lo: N, hi: N)) => … then.lo …`.
- `cong_fn(λ(s: Sigma(…)) => (s.fst, s.snd), …)` around a fact can go.
- Tried on `claude/costs` 7fba81efc: `lib/std/cost/lower_bound.hthr` had two errors, both of the first kind. With `now.before`, `now.lo` and `now.hi` in its seven claims, it checks. `lib/std/text/edit_row_is.hthr` conflicts in five places: the names of this side, and `Fits<u64>(len(row))` of the other.
- That branch and `claude/next` clash in something else: `std::num::natural::Fits` is new there, and `std::memory::store::sizes` and `std::memory::heap::runs` have a `Fits` of their own, so `store.hthr` and `heap/away.hthr` say that the name is ambiguous.
