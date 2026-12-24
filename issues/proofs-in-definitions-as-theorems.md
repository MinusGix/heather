---
title: Make the proofs inside a definition theorems of their own
status: open
labels: [elaborator,kernel,performance]
area: language
created: 2026-12-23
updated: 2026-12-24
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
