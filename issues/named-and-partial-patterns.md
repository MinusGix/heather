---
title: Name the fields in a pattern, or leave some out
status: closed
labels: [syntax, elaboration, lost-in-cutover]
area: language
milestone: [none]
created: 2026-12-24
updated: 2026-12-24
---

A pattern with field names gives the wrong field, without a word:

```heather
import std::core; import std::num; import std::data;
inductive S { R(w: Nat, h: Nat), N }
fn height(s: S) → Nat { match s { R(h := x, w := y) => x, N => 0 } }
theorem wrong: height(R(1, 2)) = 1 { Refl() }     // checks, and the height is 2
```

The names are read and dropped, so `h := x` takes the first field. Two fields of one type are enough to
get a wrong program that checks. The old checker went by name, and 30 of its library files used it.

Until this is built, a name in a pattern must be an error. The notation session is making it one
([[forms-that-are-read-and-ignored]]).

It happens on lists too: `match xs { Cons(tail := t, ..) => t, Nil => 0 }` on a `List<Nat>` checks, and `t` is the head. The old
tests are in `git show legacy-final-2026-12:lib/_tests/lang/record_pattern_tests.hthr`.

The rest of the family is refused, with a message that doesn't help:

| Written | Printed |
|---|---|
| `R(x, ..) => x`, for the first of three fields | `pattern arity` |
| `match r { R { a, .. } => a }` for a struct | `missing arm` |
| `let { a, b } := p;` | ``expected an `if` statement`` |

`let ⟨a, b⟩ := p;` and `R::mk(a, b) => …` work, by place.

## Wanted

- `C(h := x, w := y)` by name, in any order. A field that isn't named is an error, unless `..` stands at the end.
  In the old checker it was ignored without `..` too.
- `C { h, .. }` and `let { h, w } := p;`, where the name of the field is the name of the variable, and `h: x` gives it another.
- `C(x, ..)` for the first fields by place.
- A name that isn't a field, or comes twice, is an error that lists the fields.

`Surface::NamedPattern` and `RestPattern` in `crates/syntax-v2` have the names already. They have to
be put in order where `crates/elab-v2-arena/src/nominal.rs` takes the arms apart.
The old rules: `docs/language/matching/named-patterns-by-field-design.md`.

## Done when

`height(R(1, 2)) = 2` is proved by `Refl()`, and the three forms of the table check.

## Log

- 2026-12-24: The notation session put `C(h := x, ..)` in order by name. A field left out without `..`, an unknown one and one that comes twice are errors.
- 2026-12-24: Closed. `C { a, b := x, .. }`, `P { a, .. }` with the name of a structure, and `let { a, .. } := p;` check, also below other patterns and in proofs. Another name for a field is written `h := x`, as in `C(h := x)`, and not `h: x`. `crates/k1-cli/tests/fields_by_name.hthr` proves which field each name gets, and `unread_syntax.rs` has the errors.
