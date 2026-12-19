---
title: A list literal that alone fixes an implicit waits for it for ever
status: closed
labels: [frontend,elaboration,inference]
area: language
created: 2026-12-19
updated: 2026-12-19
---

A collection literal at a call is checking-only: it waits until its
parameter's type is known, since `[a, b]` could be any container. When the
only thing that could settle that type is the literal itself, it waited for
ever, and the call was refused:

```heather
record Move(n: Nat) { value: BitVec(n), dst: Nat }
fn moves({n: Nat}, ms: List<Move(n)>) → Nat { n + ms.len() }
theorem t(m: Move(4)): moves([m]) = 5 { refl }
// error: this argument of `moves` was deferred — the type of its parameter
//   `ms` still mentions an implicit that could not be inferred
```

`moves(Cons(m, Nil))` checked, because a constructor call infers. Met in the
x86-64 model ([[rattle-x86-model-adoption]]): `Sem/Access`'s
`transfer .ordinary .plain .inOrder [← m]`, where the list is the only
argument that names the width of the move.

The rule now: a literal with at least one item falls back to a list of its
first item's type, as a numeral falls back to `Nat` and a literal receiver
is already read as a list (`[b].len()`, `Inference::list_receiver`). It is
a last resort: every other argument, and the expected type, has its turn
first, so `firstOr([1, 2], 9)` still checks the literal at `List<Nat>`
because of `9`. An empty literal names no item and still waits.

`Inference::list_fallback` and `classify_application_argument`
(`crates/elab/src/inference.rs`, `crates/elab/src/lib.rs`); tests in
`lib/_tests/lang/collection_literal_fallback_tests.hthr`.

## Log

- 2026-12-19: Fixed: a list literal with an item falls back to a list of its first item's type when nothing else in its call settles its parameter's type; lib/_tests/lang/collection_literal_fallback_tests.hthr.
- 2026-12-19: 2026-12-19: The whole-library check found one more consequence. `List::insertion_sort((<=), [3, 1, 2, 1])` in `lib/_tests/std/data/sorting_tests.hthr` was refused because the section had no carrier. It now takes its carrier from the list's fallback and checks, so `sort_section_first` is a theorem rather than an expected refusal.
