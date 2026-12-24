---
title: λ (a, b) => …
status: closed
labels: [syntax,elaboration,ergonomics]
area: language
created: 2026-12-24
updated: 2026-12-24
---

`let (a, b) = p;` and `match p { (a, b) => … }` take a pair apart. A `λ` can't:

```heather
import std::core; import std::num;

theorem a: 0 = 0 { let g: Pair<ℕ, ℕ> → ℕ := λ (a, b) => a + b; Refl() }
theorem b: 0 = 0 { let g: Pair<ℕ, ℕ> → ℕ := λ ⟨a, b⟩ => a + b; Refl() }
```

    a: error: expected ;, found `=>`
    b: error: expected ;, found `⟨`

It should mean `λ p => match p { (a, b) => a + b }` for a pattern that always fits.

Two places in `lib/std/cost` want it. An operation that takes a pair, such as the comparison in `merge_sort.hthr`, is
`Plain { does: λ(p: Pair<ℕ, ℕ>) => leb(Succ(p.fst), p.snd) }`. And a claim about what a program returns is
`λ(r: Pair<List<A>, F>) => Run(f, xs, ys, r.fst, r.snd)`. An invariant about the state of a loop is the third ([[loop-state-is-a-kernel-pair]]).

`(a, b)` after `λ` could also begin two parameters without types, but `λ (a, b: ℕ) => …` has a `:`, and without one the parser reports an error today.

## Log

- 2026-12-24: Counted in the new `lib/std/text/regex`, `mem.hthr` and `examples/compiler-sketch/grep.hthr`: 43 times in 1,200 lines a `λ h =>` takes `h` apart in its first step and never uses it again.
  A `↔` between two claims with `∃` has one in each direction, `⟨λ h => { let ⟨u, v, joined, left, right⟩ := h; … }, …⟩`. It would be `⟨λ ⟨u, v, joined, left, right⟩ => …, …⟩`. Of all that was missing there, this would shorten most.
