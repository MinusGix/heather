---
title: The library should read well
reviewed: 2026-12-24
---
## Done when
Minus has read files from each folder of `lib/std` and finds in them what the style guide asks for.

## Evidence
- [regex](../lib/std/text/regex/language.hthr) is written anew: 912 lines and not 1,830. For Minus to read, with [languages](../lib/std/data/list/language.hthr) and [grep.hthr](../examples/compiler-sketch/grep.hthr).

## Resume
The move of the list functions is on `master`. The longest proofs in `std/text` and `std/world` are done but for `world/paged` and `world/in_bytes`, which another session has (section 5 says what helped). Then folder by folder: `std/core`, `std/data/list`, `std/num`.


From the style thread, 2026-12-24, evening. The task is Minus's, in their words in [the style guide, section 5](../docs/library/program-and-proof-style.md#5-what-a-finished-file-reads-like), with
[regex.hthr](../examples/compiler-sketch/regex.hthr) as the model. It needs a machine where `heather check` can run every minute, so a cloud session does it.

## Done

`[]`, `[x, y]` and `[x, ..rest]` are patterns, and goals show lists like this (660962a53). `Cons(…)` and `Nil` mean
the same, so a script can change them anywhere: the terms stay the same (`scripts/same-terms`).

## 1. Names that every file needs: done

- `Iff::refl`, `Iff::symm`, `Iff::trans` in `lib/std/core/logic.hthr`.
- [mem.hthr](../lib/std/data/list/mem.hthr): `Mem::append`, `Mem::filter`, `Mem::map` and `Mem::reverse`, each one `↔` with implicit parameters. `h.left` and `h.right` for `x ∈ xs ++ ys`.
  `if x ∈ xs` works. `List::all` and `List::any` with `List::all_iff` and `List::any_iff`.
- [flatten.hthr](../lib/std/data/list/flatten.hthr): where `xs ++ ys` and `xss.flatten()` begin, and what `map(xs, f) = ys ++ zs` says of `xs`.
- `t.lines()`, `t.cut()` and their theorems in `namespace Text`, in `std/world/text.hthr`.

`mem_filter_of` has five users in files of other sessions (`graph`, `number`, `data/tree`), so it stays until those are read through. The proofs of the old `mem_…` lemmas can become one line each then, or go.

## 2. `List::map` and the others: a script, and done

It is on `master` since 2026-12-24. What follows is how it was planned.

`scripts/list-names` does the move for a whole checkout in a minute and a half, and its first lines say what a branch does. It is a move in one commit, since the language has no alias, and a second function
that calls the first would be another term, so lemmas wouldn't fit.

Tried on a copy at 91935749e: 973 files change (869 in `lib/`), and all of `lib/` and the examples check with nothing changed by hand. A second run changes nothing. `scripts/same-terms` finds the terms of `std`,
`native` and `x86` the same, except in `reads_name` (`std/world/disk.hthr`), where the items are now written `u8` and not `BitVec(8)`.

Goes with it, by hand: about 20 lines of Heather in the strings of Rust tests, and the imports that `scripts/rattle-import` writes. A file that sees `List::map` of x86 too gets a line such as
`import x86::Init::Basic::{ List::map };`, which the script writes.

## 3. `lib/std/text`

### `regex`: done, for Minus to read

912 lines. It was 1,830, and 1,067 after the first round. What helped, and may help in the next folder:

- **Much taking apart was a sign.** In the first round, 43 times a `λ h =>` began by taking `h` apart. Nearly all of these were about two *sets of words* in general, and not about expressions: what follows after `c` in a word of `P` and then `Q`, or what a translation makes of it.
  That is [language.hthr](../lib/std/data/list/language.hthr) now, with `P.then(Q)`, `P.many()`, `P.after(c)` and `≈` for the same words. `Denotes` is said with it, and each case of an induction over expressions is one `by rw(…)`.
- 18 of the 43 are left in the regex files and `grep.hthr`. They have in common that they say what one thing *means* that isn't a set of words yet: which bytes a character has, or that a pattern is somewhere in a line. `language.hthr` has 27 patterns in a `λ`, about two for each operation, and nobody has to write them again.
- **Two facts about lists** came up again and again: what holds for all of `[x, ..xs]`, and for all of `map(xs, f)`. They are `List::each_cons` and `List::each_map`, each one `↔`.
- **Definitions first.** With `Denotes` by `∃` and `∀` the five structs were gone, and with them `congr`, `move` and `mono` lemmas for each.
- **An instance of `Setoid` with `register rw`** turns an induction over an expression into `by rw(…)` for each case.
- **Ask what the proof needs.** `table` found the largest cut below a character, with ten lemmas on `max`. It only needs that there is a cut with the same answers: one induction.
- **An `Option` in place of "0 means none, k + 1 means k"** made 14 arithmetic lemmas go.
- **The type that has the proof inside.** `utf8` carried "all of these codes are valid" through 200 lines. A list of `Char` has that already.
- **No `fuel`.** Two functions that call each other, each on a shorter list, read a pattern in one pass.
- `by ground` proves a `↔` by itself, unless an `∃` in it has to be filled.

What was missing in the language: a `λ` with a pattern (there now), [[methods-of-a-type-that-has-a-name]], [[facts-show-a-recursion-opened]], characters as patterns ([[string-char-spec-types]]) and [[small-gaps-met-in-the-text-files]].
Mended on the way: `ground` with functions that give a function, `omega` where much else is in scope, `rw` with a theorem about `f` that the solver wrote as `λ x => f(x)`, and the message for a `match` that misses a case.

### `char`, `string`, `decimal`

- `Char.valid` and what is like it **stand in bars**, `valid: ∥is_scalar(code)∥`. Then two characters with one code are the same by itself, and eight lemmas about proofs and tests were not needed any more. The same is worth a try wherever two
  values differ only in a proof: `Buffer.room`, `Lanes.full`, `Finite` in `std/float`.
- `DecEq::along(f, injective)` is the whole test for `=` on such a type.
- `decimal(n)` goes down on `n / 10` and not on a `fuel`. 279 lines became 60, and the loop of `cat` in `lib/x86` has a shorter proof too.
- `tens` and `places` stood between two ways to write a number. That the digits from the front are the same is one induction (`Digits::last` in `std/world/tells.hthr`).

Left there: `edit_row_is.hthr`, `regex/search.hthr` and `regex/table.hthr`.

## 4. `↔` as a rule

Asked: what does it cost that `by simp` takes `Mem::append`?

- `by simp` is an old engine (`crates/k1-tactics/src/lib.rs`, 380 lines). It proves only equations, knows no binders and no `≈`, and matches first-order. `↔` in there would be a second engine in it. I'd leave it.
- **`rw` is the right place.** It goes along `=` and `≈` through whatever a theorem says respects `≈` (`register rw`), and says today "rw works along `=` and `≈`". `↔` is a `≈` between statements. If the type of statements gets
  a `Setoid` with `↔`, then `iff_and_congr`, `iff_or_congr`, `iff_not_congr`, `iff_imp_congr`, `iff_forall_congr` and `iff_exists_congr`, which are all there, are the rules that `rw` asks for. New in the elaborator
  (`tactics/step.rs`): that a statement can itself be the place that changes, where the proof is `h.mpr`, and that `Iff` is read as the `≈` of statements. My guess is 100 to 200 lines, and a day with its tests.
- With that, `rw(Mem::append, Mem::filter)` does the step. "Again and again until nothing fits" is then small on top, and could replace the old `simp`.
- `by ground` has no `↔` in it either. A fact `P ↔ Q` could be read there as `P → Q` and `Q → P`.

This is the area of the notation session, so I did nothing about it.

## 5. The longest proofs in `std/text` and `std/world` (2026-12-25)

17 files, 50,000 characters less of 315,000. `lines.hthr`, `terminal.hthr` and `find_word.hthr` changed most. What helped:

- **Say what a loop finds by places, not by three lists.** `line_start_finds` says which places of `xs` have a newline. What that means for the text as `before ++ line ++ rest` is one theorem after both loops,
  with `window_append` and `Text::lines_append`. Before, each loop carried the three lists through every round.
- **`Loop::keeps` with one claim** in place of `repeat_rule` with two, and functions that say one round again aren't needed.
- **`decreases` on a theorem** in place of `measure_induction`. That needed the statement twice, a size, and pairs where two things change. There is none left in these folders.
- **`match is: f(x)` and a lemma that takes `is`** in place of a type that carries the reason along. `ask_until` lost 100 lines that way.
- **One theorem with an `if` for what stands at a place after a write** (`with_byte_get`) is what `ground` needs. Two theorems with conditions aren't.
- **`by ground` with the definitions and one or two facts** did most cases of an induction over an input, where the old proof went step by step with `rw`, `trans` and `cong_fn`. Where it unfolds too much
  (`width` in `utf8.hthr`, a table of 256 values), `by rw(…)` is better.
- `have x: T := e; x` at the end of a proof, to change how a goal is written, is hardly ever needed now.

Mended in `ground` and `omega` on the way, each because a loop over words needed it: rules that find a proof in bars, `if h: a && b` where a part is known, `(i + j).toNat()`, matches on `n + 1`,
`¬(a != b)`, cases that the numbers rule out, and five ways in which `ground` could make a proof that the kernel refuses.
Left: [[untyped-have-from-the-equation-of-an-arm]], and `xs ++ []`, which `ground` knows only if it gets `append_nil`.
