---
title: The library should read well
reviewed: 2026-12-24
---
## Done when
Minus has read files from each folder of `lib/std` and finds in them what the style guide asks for.

## Evidence
- [regex](../lib/std/text/regex/language.hthr) is written anew: 1,060 lines and not 1,830. For Minus to read, with [grep.hthr](../examples/compiler-sketch/grep.hthr).

## Resume
`List::map` and the other list functions move in one commit, by a script that branches can run too. Then folder by folder, beginning with the rest of `std/text`.


From the style thread, 2026-12-24, evening. The task is Minus's, in their words in [the style guide, section 5](../docs/library/program-and-proof-style.md#5-what-a-finished-file-reads-like), with
[regex.hthr](../examples/compiler-sketch/regex.hthr) as the model. It needs a machine where `heather check` can run every minute, so a cloud session does it.

## Done

`[]`, `[x, y]` and `[x, ..rest]` are patterns, and goals show lists like this (660962a53). `Cons(…)` and `Nil` mean
the same, so a script can change them anywhere: the terms stay the same (`scripts/same-terms`).

## 1. Names that every file needs: done

- `Iff::refl`, `Iff::symm`, `Iff::trans` in `lib/std/core/logic.hthr`.
- [mem.hthr](../lib/std/data/list/mem.hthr): `Mem::append`, `Mem::filter`, `Mem::map` and `Mem::reverse`, each one `↔` with implicit parameters. `h.left` and `h.right` for `x ∈ xs ++ ys`.
  `if x ∈ xs` works. `List::all` and `List::any` with `List::all_iff` and `List::any_iff`.
- [flatten.hthr](../lib/std/data/list/flatten.hthr): where `xs ++ ys` and `xss.flatten` begin, and what `map(xs, f) = ys ++ zs` says of `xs`.
- `t.lines`, `t.cut` and their theorems in `namespace Text`, in `std/world/text.hthr`.

`mem_filter_of` has five users in files of other sessions (`graph`, `number`, `data/tree`), so it stays until those are read through. The proofs of the old `mem_…` lemmas can become one line each then, or go.

## 2. `List::map` and the others

`map`, `filter`, `find`, `len`, `nth` are in `std/data/store/support.hthr`, `foldl`, `foldr`, `update`, `count` in `std/data/list/pointwise.hthr`, `take`, `drop`, `rev`, `append` in
`std/data/list/list.hthr`. An alias does not exist in the language, and a second function that calls the first would be another term, so lemmas wouldn't fit. So it is a move in one commit,
and branches run the same script, by the recipe in `scripts/native-names`.

- The `rename` example of heather-syntax-v2 can't do it as it is. The rule `map=List::map` is for families: it makes `List::map::append` of `map_append`, and even
  `List::map::retraction` of a theorem about functors, and leaves `map` itself alone. It needs a rule for one whole name without `_`, for example `map==List::map`. That is a line in `main` (`whole: true`).
- Then `scripts/dot-calls` with the same rules, `heather fmt --write`, a check of all of lib/, and `scripts/same-terms`.
- `lib/x86` has a `List::map(f, xs)` of its own, with the arguments the other way round, and also `filter`, `foldl`, `foldr`, `take`, `drop`. 25 files see both.
- I'd move all of the table in issues/names-into-namespaces.md at once, and not just four: each such commit costs every branch a merge by the recipe.

## 3. `lib/std/text/regex`: done, for Minus to read

1,060 lines, and it was 1,830. What helped, and may help in the next folder:

- **Definitions first.** With `Denotes` by `∃` and `∀` the five structs were gone, and with them `congr`, `move` and `mono` lemmas for each.
- **What is left is about lists.** The case of `Star` was 40 lines about regular expressions. It rests on one fact about `flatten` now, and that is in `List`.
- **An instance of `Setoid` with `register rw`** turns an induction over an expression into `by rw(…)` for each case.
- **Ask what the proof needs.** `table` found the largest cut below a character, with ten lemmas on `max`. It only needs that there is a cut with the same answers: one induction.
- **An `Option` in place of "0 means none, k + 1 means k"** made 14 arithmetic lemmas go.
- **The type that has the proof inside.** `utf8` carried "all of these codes are valid" through 200 lines. A list of `Char` has that already.
- `have` with a type before a `rw`, and `by ground(h, ih.mp)` for a step that only sorts cases.

What was missing in the language: [[lambda-takes-a-pattern]] (43 places), [[methods-of-a-type-that-has-a-name]], [[facts-show-a-recursion-opened]] and [[small-gaps-met-in-the-regex-files]].
A mistake in `ground` with functions that give a function is mended.

## 4. `↔` as a rule

Asked: what does it cost that `by simp` takes `Mem::append`?

- `by simp` is an old engine (`crates/k1-tactics/src/lib.rs`, 380 lines). It proves only equations, knows no binders and no `≈`, and matches first-order. `↔` in there would be a second engine in it. I'd leave it.
- **`rw` is the right place.** It goes along `=` and `≈` through whatever a theorem says respects `≈` (`register rw`), and says today "rw works along `=` and `≈`". `↔` is a `≈` between statements. If the type of statements gets
  a `Setoid` with `↔`, then `iff_and_congr`, `iff_or_congr`, `iff_not_congr`, `iff_imp_congr`, `iff_forall_congr` and `iff_exists_congr`, which are all there, are the rules that `rw` asks for. New in the elaborator
  (`tactics/step.rs`): that a statement can itself be the place that changes, where the proof is `h.mpr`, and that `Iff` is read as the `≈` of statements. My guess is 100 to 200 lines, and a day with its tests.
- With that, `rw(Mem::append, Mem::filter)` does the step. "Again and again until nothing fits" is then small on top, and could replace the old `simp`.
- `by ground` has no `↔` in it either. A fact `P ↔ Q` could be read there as `P → Q` and `Q → P`.

This is the area of the notation session, so I did nothing about it.
