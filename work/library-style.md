---
title: The library reads well
reviewed: 2026-12-24
---
## Done when
Minus reads a file of `lib/std` and finds nothing in the way: methods, signs, lists as `[x, ..rest]`, no `= true`, and one `↔` with implicit parameters for each fact. The rules are in [the style guide, section 5](../docs/library/program-and-proof-style.md#5-what-a-finished-file-reads-like), with [regex.hthr](../examples/compiler-sketch/regex.hthr) as the model.

## Resume
The editor session does it, in the cloud, since it needs a machine where `heather check` can run every minute. First the names of part 1, then `lib/std/text/regex` and `grep.hthr`, which Minus reads before the other folders follow. All of what follows is by the style thread, 2026-12-24, and from reading only.

## Handoff

`[]`, `[x, y]` and `[x, ..rest]` are patterns, and goals show lists like this (660962a53). Nothing in the library uses them yet. `Cons(…)` and `Nil` mean
the same, so a script can change them anywhere: the terms stay the same (`scripts/same-terms`).

## 1. Names that every file needs

Only new names, so no branch breaks. In `lib/std/core/logic.hthr`: `Iff::refl`, `Iff::symm`, `Iff::trans` (today `iff_refl`, `iff_sym`, `iff_trans`; `h.symm` and `h.trans(g)`
work on `↔` already). Beside `Mem` in `std/data/list`: `Mem::append`, `Mem::filter`, `Mem::map`, `Mem::reverse`, each one `↔` with implicit parameters. The proofs are there, as
`mem_append_iff`, `filter_member` with `mem_filter_of`, `mem_map` with `mem_map_inv`, `mem_rev`. `Mem::left` and `Mem::right` for the step that is taken most.
`mem_filter_of`, which I wrote on 2026-12-24, then goes: one user, grep.hthr.

`Text` is `fn Text → Sort { List<u8> }` in `std/world/text.hthr`, and `lines` is in `std/world/lines.hthr`, which imports reading and writing. For `t.lines`, `cut`, `onto`, `lines` and
their theorems go to `std/world/text.hthr`, in `namespace Text`.

## 2. `List::map` and the others

`map`, `filter`, `find`, `len`, `nth` are in `std/data/store/support.hthr`, `foldl`, `foldr`, `update`, `count` in `std/data/list/pointwise.hthr`, `take`, `drop`, `rev`, `append` in
`std/data/list/list.hthr`. An alias does not exist in the language, and a second function that calls the first would be another term, so lemmas wouldn't fit. So it is a move in one commit,
and branches run the same script, by the recipe in `scripts/native-names`.

- The `rename` example of heather-syntax-v2 can't do it as it is. The rule `map=List::map` is for families: it makes `List::map::append` of `map_append`, and even
  `List::map::retraction` of a theorem about functors, and leaves `map` itself alone. It needs a rule for one whole name without `_`, for example `map==List::map`. That is a line in `main` (`whole: true`).
- Then `scripts/dot-calls` with the same rules, `heather fmt --write`, a check of all of lib/, and `scripts/same-terms`.
- `lib/x86` has a `List::map(f, xs)` of its own, with the arguments the other way round, and also `filter`, `foldl`, `foldr`, `take`, `drop`. 25 files see both.
- I'd move all of the table in issues/names-into-namespaces.md at once, and not just four: each such commit costs every branch a merge by the recipe.

## 3. `lib/std/text/regex`

Who uses it from outside: `lib/std/text.hthr`, grep.hthr, a line in `crates/k1-cli/tests/library.rs`, and four names in `crates/k1-cli/tests/unfinished/std.txt`. So the names inside are free, but for `Regex`,
`parse`, `parse_codes`, `codes`, `accepts`, `matches`, `Denotes`, `matches_iff`, `Dfa`, `Dfa::longest`, `automaton_simp`, `RegexTable` and `utf8_string`.

The order: core, language, then dfa, longest, table, utf8, utf8_string, each checked before the next.

- **core**: the definitions of the sketch, `matches` by `foldl` as today, since `matches([c, ..w])` then computes to the next step. `in_range` is `lo <= c && c <= hi`. The parser: one struct `Parsed`, and `let p <- …;` on `Option` in place
  of `match … { None => None, Some(p) => … }`, which is ten times in there. `RegexDefinition` has no user.
- **language**: `Denotes` as in the sketch. That replaces `Split`, `Letter`, `Starred`, `Each` and `move`. `Each(P, ws)` is `∀ p ∈ ws, P(p)`.
  Every fact is there up to three times: `nullable_iff`, `nullable_sound`, `nullable_complete`, and so for `deriv`, `matches`. Keep the `↔`, callers write `.mp` and `.mpr`.
- **dfa**: `Regex::eqb` with its two theorems is what `DecidableEq` derives. `same_refl`, `same_sym`, `same_trans` are a `Setoid`, and then `rw` works along it. `run_from_both` and `run_from_either` are `run_from_product`.
- **longest**: the `Succ(k)` for "a prefix of length k" and 0 for "none" is an `Option<ℕ>`. This makes the arithmetic lemmas (`decode`, `not_none`, `name_one`, `name_step`, `bound_*`) go away.
- **table**: the chains of `Bool::and_true_split` go away with `&&` read as `∧`. `list_any_bit` and `list_all_bit` are `List::any` and `List::all`.
- **utf8**: `le_decb(lo, hi)` as a parameter is `if lo <= hi`. `Regex::advance(lo, k)` is `lo + k`.

This is from reading. None of it is checked.

## 4. `↔` as a rule

Asked: what does it cost that `by simp` takes `Mem::append`?

- `by simp` is an old engine (`crates/k1-tactics/src/lib.rs`, 380 lines). It proves only equations, knows no binders and no `≈`, and matches first-order. `↔` in there would be a second engine in it. I'd leave it.
- **`rw` is the right place.** It goes along `=` and `≈` through whatever a theorem says respects `≈` (`register rw`), and says today "rw works along `=` and `≈`". `↔` is a `≈` between statements. If the type of statements gets
  a `Setoid` with `↔`, then `iff_and_congr`, `iff_or_congr`, `iff_not_congr`, `iff_imp_congr`, `iff_forall_congr` and `iff_exists_congr`, which are all there, are the rules that `rw` asks for. New in the elaborator
  (`tactics/step.rs`): that a statement can itself be the place that changes, where the proof is `h.mpr`, and that `Iff` is read as the `≈` of statements. My guess is 100 to 200 lines, and a day with its tests.
- With that, `rw(Mem::append, Mem::filter)` does the step. "Again and again until nothing fits" is then small on top, and could replace the old `simp`.
- `by ground` has no `↔` in it either. A fact `P ↔ Q` could be read there as `P → Q` and `Q → P`.

This is the area of the notation session, so I did nothing about it.
