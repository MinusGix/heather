---
title: Short proofs that a loop over a buffer does the right thing
status: open
labels: [ownership, tactics, proofs, ergonomics, lost-in-cutover]
area: heather-in-heather
milestone: [lang-proof-modularity, tac-general]
created: 2026-12-04
updated: 2026-12-24
---

Union-find is 25 lines of program. In December 2026 the proof that it is right took 280 lines,
without axioms: the classes of `a` and `b` are joined and every other class stays. A search for a byte
took 60 lines of proof for 8 lines of program. That is too much for someone who only wants
to be sure of a small function.

The program can be written today:

```heather
while x < n && parent[x] != x { x := parent[x]; }      // climb to the root
```

and the library has a rule for each kind of loop (`Loop::repeat_rule`, `Loop::count_rule`,
`Loop::each_rule`). Nobody has yet proved a program of this size with them.

## Where the length came from

1. **The invariant wasn't at the loop.** It became premises of a separate theorem
   ([[loop-invariant-in-source-k1]]).
2. **Reading after a write.** `p.put(i, v)` read at `j` needs a law for `i = j` and one for `i ≠ j`,
   and the tactics must use them without being told.
3. **Numbers and words.** A write is at `i.toNat()`, and the program knows `y ≠ x` about words.
4. **Tests against facts.** `if x < q && q < n` gives a `Bool`, and the proof has `x < q`.
5. **Joining two classes** is a statement with `∨` and `∧` that no tactic took apart.
6. **A tactic that gives up** should name the branch it was in, and not only a used-up budget.

A trick that helped: link the root with the smaller number under the larger one. Then
`i <= parent[i]` always holds, and the climb ends by a plain measure. Linking by size needs more.

## Done when

Three programs over buffers have such proofs, each at most twice as long as its program:

- union-find: after `union(a, b)` the two have one root, and other classes are unchanged,
- insertion sort: the result is sorted and has the same elements,
- a lexer: its pieces cover the text and don't overlap.

Each theorem then holds for the machine code as well, because that returns what the function returns.

## What it assumes from elsewhere

- The tactics have their own issues. A new gap that this work finds is filed there.

The old proofs are `git show legacy-final-2026-12:lib/_tests/lang/ownership/owned_union_find_tests.hthr`.

The text before the move to K1: `git show legacy-final-2026-12:issues/owned-behavioral-proof-ergonomics.md`.
