---
title: What the optimizer has to find
status: open
labels: [native, function-ir, optimizer, memory, ownership, lost-in-cutover]
area: heather-in-heather
milestone: [nc-optimizer]
created: 2026-11-25
updated: 2026-12-24
---

The optimizer is in `lib/native/optimize`, and `docs/native/compiler-design.md` §9 says how it works. This was the first example, and it comes out as wanted
(`get` in `lib/native/examples/loops.hthr`):

```
fn get(xs: List<u8>, i: u64, h: i.toNat() + 1 < len(xs)) → u64 {
    let a := xs[i].as_u64();
    let b := xs[i + 1].as_u64();
    let c := xs[i].as_u64();      // the same byte again
    (a + 0) * 8 + b + c
}
```

Wanted: two loads, a shift, and two additions.

## What is there

Theorems in `lib/native/examples/optimized.hthr` count what is left of each example, so each of these fails if the optimizer gets worse:
arithmetic with constants, the same value once, unused values, a load of what was stored, tests that are known, a loop with a few known rounds, work before a loop, divisions by constants, two branches for `a && b`, stores that are overwritten, a load that only one arm needs.

## What isn't

- **A store that is overwritten in another part of the program**, past a label or in a loop, stays. In a row, and through tests, it goes (`lib/native/examples/stores.hthr`).
- **A few rounds of a loop in one**, where their number isn't known. The theorem has it, and no plan asks for it.
- **The same exit twice**: `mov eax, 0` once for each guard, and a constant kept in a register after a loop. That is more for the machine stage.

## What it has to find

§16 says that part C is strong when it finds everything that `gcc -O2` does without vectors. The old optimizer found these, and
each made real programs smaller:

- arithmetic with constants: `x + 0`, `x * 8`, `(i + 4) + 1`, a field's offset `32 + 16`, `x - 1` as `add -1`
- the same value computed twice, and a value that nobody uses
- a load of what was just stored (1, 2, 4 and 8 bytes), and a store that is overwritten
- a test whose answer is known, such as a bounds test inside the arm of the same test
- a small loop copied a few times, and a loop with a known small number of rounds gone altogether

In bytes of code: `uf_find` 224 to 143, `uf_union` 439 to 314, `sort_u64` 461 to 347, `lex_toks` 1277 to 980,
`wc_c` 1025 to 839, `memchr8` 134 to 84.

The old one did *not* find these, so they are good tests:

- a value that is the same in every round computed once before the loop. Its `score` divided by 3 in each round.
- several exits that do the same shared: `sparse_has` had `mov eax, 0` once for each guard
- a constant kept in a register after a loop

The table "Please send" in §10 has the first things that the way down needs, with measurements: a branch in a branch for
`a && b`, nothing that isn't used, the new index computed last, constants at their use.

## Two warnings

- **Folding can hide things from later steps.** When `(i + 60) + 1` became `i + 61`, four byte loads were no longer
  joined into one word, and SHA-256 grew by a tenth. Whatever joins loads or removes tests must see through both forms.
- **A store that clears a secret isn't dead** ([[native-secret-erasure]]).

Other issues own single things: [[rotate-idiom-pass]], [[function-ir-divide-rows-remaining]],
[[bytes-level-branchless-select]], [[bytes-level-copy-and-halfwords]], [[optimizer-rules-as-theorems]],
[[facts-on-demand]].

## Done when

`get` above becomes the wanted code, and for each line of the list a routine in `lib/native/examples` has a theorem or test about
its code that fails without the optimization.

## Worth reusing

`git show legacy-final-2026-12:docs/native/optimizer-design.md`, and beside
`git show legacy-final-2026-12:lib/native/bytes_level/bytes_level_replay.hthr` the files `bytes_level_licm`, `_unroll`, `_loop_dead`.

The text before the move to K1: `git show legacy-final-2026-12:issues/bytes-level-passes.md`.

## From merged issues

- [[function-ir-pass-arithmetic-folds]]: SHA-256 computed the offsets of fields (`32 + 16`) and `i + 0` while it ran, because the sums came from functions that were placed inside. The laws needed hold at every width: a constant of a sum, difference or product is the sum, difference or product of the constants.
- [[optimizer-constant-index-recognisers]]: The case: `(i + 4) + 1` was left alone on purpose, because the steps that join loads and drop bounds tests looked for `i + c` with `c` in a register. The better way is that they read an index in one normal form, base and constant.
- [[helper-body-interface-trim]]: A small function that was called inside a loop kept every value in scope as a parameter. That cost seven moves for each word read. Only what the body reads may be a parameter, also for loops and for code after a join.
