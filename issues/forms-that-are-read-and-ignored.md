---
title: Forms that are accepted and mean nothing
status: open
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
