---
title: Make the proofs inside a definition theorems of their own
status: closed
labels: [elaborator,kernel,performance]
area: language
created: 2026-12-23
updated: 2026-12-28
---

A record of a category, functor or adjunction holds its laws as proofs, and they are part of the definition's term:

    fn prod_functor(…) → Functor(…) { Functor { obj: …, map: …, map_id: { calc … }, map_comp: { calc … } } }

A definition can be unfolded, so whatever unfolds `prod_functor` carries those proofs along, and compares or copies
them even where only `obj` matters. The four slowest declarations of the library in the small kernel are of this
kind: `adj_to_hom`, `Yoneda::embedding`, `prod_functor` and `adjunction_monad`, all in `std::category`. A theorem's
proof is never unfolded, and the kernels can check it on another core, after the statements.

The elaborator could make each proof in a definition a theorem of its own, over the variables that it uses, and put
a call of it in the definition. A field counts as a proof if its type is a proposition. Then printing and
`--deny-axioms` need names for them, such as `prod_functor::map_id`, which a reader could also cite.

This changes what the elaborator produces, so it needs a new cache key and a full run.

## Done when

The proofs of a record value are theorems, `tests/library.rs` still passes with no higher limit, and the steps that
the small kernel takes for `std::category` are recorded here before and after.

## Log

- 2026-12-24: Loops need this too. A loop that counts with a word has its proof that it ends in its term: m - (i + n).toNat() < m - i.toNat() for m < pow(2, 64), by omega. The small kernel does not finish that proof in 5 million steps, nor in 50 million within two minutes. As a theorem with a name it is one unfinished entry, and a function that calls the theorem finishes. As it is, 58 entries of std/data/lanes are unfinished (tests/library.rs), since each loop, its equation and the theorems about it carry a copy. The source has no way to name the proof: `decreases` takes no proof.
- 2026-12-28: Added `crates/elab-v2-arena/src/lift.rs`, `prop` field declarations (used on `Category::eqv`, `HSetoid::rel`, `Setoid::same`), and dynamic lifted-theorem layouts (`<owner>#proof/<label>`) in `crates/k1-modules`. Transparent `fn` / `inst fn` record proof fields, `MkSquash` proof terms, and loop termination / inner proofs are now lifted into standalone opaque theorems and reused consistently across `loop_eq` and dependent type positions.
  - `std::category` solo small-kernel replay (`lib/std/category.hthr`, release binary):
    - Before (2,473 entries, 1,065,299 bytes): 6,883 ms at 100M fuel (0 unfinished); 6,780 ms at 20M (0); 3,964 ms at 5M (2 unfinished); 2,279 ms at 1M (9 unfinished, 3 dependent); 1,790 ms at 500k (13 unfinished, 6 dependent).
    - After (2,614 entries, +141 lifted theorems, 1,110,059 bytes): 1,565 ms at 100M fuel (0 unfinished, **4.4× faster**); 1,577 ms at 20M (0); 1,595 ms at 5M (**0 unfinished**, down from 2); 1,538 ms at 1M (**1 unfinished**, 1 dependent, down from 9); 1,481 ms at 500k (11 unfinished, 11 dependent); 1,082 ms at 100k (60 unfinished, 114 dependent).
  - Full `tests/library.rs` (all 7 groups pass with unchanged fuel limits):
    - `category` (1,215 decls), `k1` (1,835 decls), `mathematics` (7,182 decls), `shifts`: 0 unfinished.
    - `std::data::lanes` in `unfinished/std.txt` (at 4M write threshold): **16 → 8 unfinished (-50%)**.
    - `unfinished/std.txt` total: **737 → 699** (`-48` previously unfinished declarations finish at 4M fuel, `-59` at 5M; `+10` newly lifted `#proof/*` theorems whose parent declarations were already on `unfinished/std.txt`).
    - `unfinished/cost.txt` total: **25 → 25** (`-1` `merge_sort_eq`, `+1` `lower_bound::loop#proof/0`).
  - Remaining limitation: packed multi-slot loops restrict nested lifts inside `step`/`cond` to outer variables (`< outer_uses`) so `loop_eq` state unpacking stays unchanged, leaving 8 packed-loop entries in `std::data::lanes`.

