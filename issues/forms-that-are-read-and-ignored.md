---
title: Forms that are accepted and mean nothing
status: closed
labels: [syntax, elaboration, bug, lost-in-cutover]
area: language
milestone: [none]
created: 2026-12-24
updated: 2026-12-24
---

The parser takes about 20 forms that nothing after it reads. The file checks, and means something else than
it says. Tried with the checker of 2026-12-24:

| Written | What happens |
|---|---|
| `R(h := x, w := y) => …` | the names are dropped, and `x` is the first field ([[named-and-partial-patterns]]) |
| `while c invariant (1 = 2) decreases i { … }` | the invariant isn't checked ([[loop-invariant-in-source-k1]]) |
| `import std::core as c;` | imported without the name `c` ([[import-with-another-name]]) |
| `class D<A> { fn go(a: A, n: Nat) → Nat }` | the parameters are dropped, and `go` is a `Nat` ([[class-members-written-as-functions]]) |
| `partial fn` | the same as `fn` ([[partial-fn-means-fn]]) |
| `codata Stream { … }` | the same as `inductive` ([[codata-means-inductive]]) |
| `pkg fn` | public |
| `theorem t: P unfolding f { … }` | nothing is unfolded |
| `spec fn`, `csimp theorem`, `laid struct` | the first word is ignored |
| any other word: `nonsense fn a(n: Nat) → Nat { n }`, `nonsense(3, foo) fn …` | the same |

The notation session makes each of these an error, and that is what this issue is about. A form that is
wanted back has an issue of its own, linked above.

**No issue asks for these words back**, and I propose to leave them out: `spec` (every function can be used in a proof
now), `pkg` (one old file used it, and `priv` exists), and `unfolding` (one old file). What `laid` was for,
the layout of a struct in memory, is in [[owned-packed-records-followups]], and `regex` in [[regex-dfa-compiler]].

There are 73 variants of `Surface` in `crates/syntax-v2/src/lib.rs`. The audit counted 13 that the elaborator reads,
11 that are only for the formatter, and 49 that nobody reads. A `match` without a last arm for "everything else", in one place
of `crates/elab-v2-arena`, would make the compiler of Heather itself point out the next one.

## Done when

Each line of the table is refused with a message that names the form, a new variant can't be forgotten, and
`lib/` still checks.

## Log

- 2026-12-24: The notation session made each line of the table an error. `crates/syntax-v2/src/readers.rs` says for every variant of `Surface` who reads it or what to write instead. It is a `match` without a last arm, so a new variant doesn't compile without an answer.
- 2026-12-24: Closed, after looking for more in two ways.
  - *The parser.* `crates/syntax-v2/tests/every_word_counts.rs` takes each word out of programs that have every form, and puts another name or number in its place. The tree has to change. Only the last comma or semicolon of a list may go. It found nothing, and it finds a word that a later change forgets.
  - *What comes after it.* The same was done with the checker and six of the twelve files with programs in `crates/k1-cli/tests` (`matches`, `calls`, `data`, `division`, `fields_by_name` and part of `goals`), each word once. What still checks has the same meaning (`=` for `:=`), or is a new name, or an argument that can be found.
  - By hand, about 100 small programs. Two were read and ignored: `pub`, also as `pub priv fn`, and a parameter of a section that nothing in it mentions, as in `section<A: Nosuch> { … }`. Both are errors now.
- What this can't find is a word that is read and means something else than one thinks. `match c { Red => 1, Gren => 2 }` checks, since `Gren` is a new variable for all other colours ([[misspelled-constructor-catches-all]]).
