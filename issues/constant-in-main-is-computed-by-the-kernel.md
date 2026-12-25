---
title: A program that computes for long with a number in its source can't be compiled
status: open
labels: [native,reader,kernel,performance]
area: heather-in-heather
milestone: [nc-programs]
created: 2026-12-25
updated: 2026-12-25
---

A program that computes for long with a number in its source can't be compiled:

```heather
fn sum_to(n: u64) → u64 {
    let mut s: u64 := 0;
    for i in n { for j in n { s := s + i * j; } }
    s
}

fn main(out: &mut Output) → Result<Unit, Error> { write_number(&mut out, sum_to(3000)) }
```

```text
cannot compile main: the kernel ran out of steps before it could decide this declaration. It may still be correct.
The tactic found a proof, but it is too long. …
```

With `sum_to(5)` it is compiled. If the number comes from outside, from an input or the arguments, it is compiled too, since then there is
nothing to compute. So nearly every program is fine, but not the first one that somebody tries, such as "the primes below 500".

## Why

The kernel computes the sum while it checks the proof. It has to see that `started(…)` and what the reader has put together are the same.
Both have the call `sum_to(3000)` in them, but one has it as `main(out).fst` and the other as `write_number(out, sum_to(3000)).fst`.

- Two *calls* are compared without computing them: the newer name is unfolded first, and then both sides are the same
  (`unlike` in `crates/k1-arena/src/calls.rs`).
- A *field* of a call, `f(x).fst`, isn't a call for `unlike`, and neither is a `match` on one. Then both sides are worked out to the end.

A program that asks Linux for something before it computes stops early there, since nobody knows the answer. That is why the primes with the
memory in their hands never showed it.

## What I tried, on 2026-12-24

Seven small functions, `slow(500)` with one loop in another, that return a word, a pair or an `Option`:

| | The result is passed on | A field is used | A `match` on it |
| --- | --- | --- | --- |
| as it is | a word: yes. A pair: no | no | no |
| The reader records a call as the source writes it, with one equation between the two whole values (`read_same`) | yes | no | no |
| `unlike` compares the arguments of a field or a `match`, too, and unfolds one side if only one is a call | yes | no | yes, for a function without an output |

Neither is enough. With the second one a proof in `lib/x86/Proofs/Encode/Terms/Forms/Arithmetic.hthr` isn't elaborated any more, and I didn't
look for the reason. It is a change of a kernel, so Minus has to agree to it first. Neither is pushed.

## Until then

Read the number from an input, or give the function a parameter for it that comes from outside.

[[native-reader-number-inside-a-heap]] may be the same.

## Done when

`main` above is compiled, and `primes_below(500)` with a vector too.
