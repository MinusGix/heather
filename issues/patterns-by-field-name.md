---
title: Match a record by its field names
status: open
labels: [patterns, elaborator, syntax, lost-in-cutover]
area: language
created: 2026-12-24
updated: 2026-12-24
---

A match on a record can't name the fields, and one form is accepted with another meaning. With `record Point { x: Nat, y: Nat }`:

| Written | Today | Works instead |
|---|---|---|
| `match p { Point { x, y } => … }`, `Point { x, .. }` | "missing arm" | `Point::mk(x, y)`, `⟨x, y⟩` |
| `let { x, y } := p;` | "expected an `if` statement" | `let ⟨x, y⟩ := p;` |
| `match xs { Cons(tail := t, ..) => t, Nil => 0 }` | **accepted, and `t` is the head** | every field by position |

The last one is a trap: the name of the field is dropped without a word.

    fn a(xs: List<Nat>) → Nat { match xs { Cons(tail := t, ..) => t, Nil => 0 } }
    theorem s(): a([7, 8]) = 7 { Refl() }

The old checker took all three, also with a pattern for a field, `VEnt { obj, mode := Writing, .. }`. Patterns by name matter most for records with many fields: the reader sees which field it is, and adding a field doesn't break every match.

Two more forms that the old checker didn't have either, and that a decoder or a state machine wants: one arm for two constructors, `Red | Green => …`, and an arm with a test, `k if k < 3 => …`.

List patterns are in [[collection-literal-spread]], numbers at word types in [[decimals-suffixes-and-word-patterns]].

## Done when

The lines of the table check, and the third takes the tail. The old tests are carried over: `git show legacy-final-2026-12:lib/_tests/lang/record_pattern_tests.hthr`. The two new forms are accepted or have a decision here.
