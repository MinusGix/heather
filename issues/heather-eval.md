---
title: Evaluate an expression and see its value
status: open
labels: [cli, ergonomics, lost-in-cutover]
area: infrastructure
milestone: [none]
created: 2026-12-23
updated: 2026-12-23
---

`heather eval file.hthr 'term'` printed what a closed expression evaluates to. It is the first thing
someone wants after writing a function, and the quickest way to see that a definition is wrong
before proving something about it.

Today there is `heather run main::sum 10,20,12`. It compiles the function with C, so it
takes and gives only numbers, booleans and lists of numbers, refuses `*`, and wants a
name instead of an expression. The C path goes away ([[no-c-in-the-build]]).
Here it says `cannot compile halves: a compiled function takes and gives only Nat, Bool and
List<Nat>`:

```heather
import std::core;
import std::num;
fn halves(n: Nat) -> Option<Nat> { if n % 2 = 0 { Some(n / 2) } else { None } }
// wanted: heather eval main.hthr 'halves(10)'   prints  Some(5)
```

## Wanted

- Any closed expression in the scope of a file or project, printed as one would write it.
- Data of any type: `Some(5)`, `{ x := 1, y := 2 }`, strings as text, words in the bits of their type.
- A long value is cut, and says so. An endless one stops at a limit with a message.
- The output says that this is an evaluation and no proof. The old one had `--check`, which let
  the kernel confirm the printed value.

The fast kernel can evaluate already. The old printer lost sharing: a list of 24 words
made with `BitVec::ofNat` from a computed list ran out of fuel, while adding the same list up took 2 seconds.
Force each element once. Reusable for the printed form:
`git show legacy-final-2026-12:crates/cli/src/eval.rs`.

## Done when

`heather eval` prints values of `List`, `Option`, a struct, a `String` and a word of 32 bits.

## From merged issues

- [[eval-prints-ofnat-list-out-of-fuel]]: The test for lost sharing: the table of a regex for [0-9a-f]+ with 3 states, 24 numbers mapped through BitVec::ofNat. 6 words printed, 24 ran out of fuel, while the kernel computed with all of them at once.
- [[eval-ignores-expectations]]: When it comes back, it has to work in a file that also has errors: the old one refused to evaluate anything if a test of a refusal was in the file.
