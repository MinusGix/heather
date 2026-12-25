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

## What works since 25 December

The proof that `heather build` writes around `main` runs nothing any more. It goes from one whole call of `main` to the next (`Standalone::Gives` in [whole.hthr](../lib/native/whole.hthr)), and two calls are compared by what they are given. So this is compiled, and was not before:

```heather
fn main(out: &mut impl Write) → Result<Unit, Error> {
    let mut i: u64 := 0;
    while i < 3000 {
        out.write(b"Hello!\n")?;
        i := i + 1;
    }
    Ok(())
}
```

Still refused: the example at the top, and the loop above with `let _ := out.write(…)` in place of the `?`. There it is the reader's proof that `main` and what it has put together are the same.

## What is left is in the kernel (question 169)

The reader ends with *a call and its own body are equal*, `f(x) = match … { … }`. `unlike` unfolds definitions only as long as both sides are calls, and the body of `f` is a `match` or a field here. So both sides are worked out to the end, and with a constant that means every round of the loop. No other proof term avoids this: whatever the reader writes, at some point `f(x)` has to become its body.

Two parts, and each needs the other:

1. *In the kernel:* before `unlike` gives up, it unfolds a side that is a call, and looks whether it is the other side as it is written (`alike`). That is one more quick yes, and a "no" changes nothing: both sides go on as they were. This is less than the second trial above, which also handed back other terms.
2. *In the reader:* it says the equation for any number, `λ c => Refl()`, and puts 3000 in for `c` afterwards. With a variable the loop stops at its first test. If a proof in the program needs to know the number, it stays as it is today.

I haven't tried either, since a kernel is Minus's to decide.

## Until then

Read the number from an input or from the arguments, or give the function a parameter for it that comes from outside.

[[native-reader-number-inside-a-heap]] may be the same.

## Done when

`main` above is compiled, and `primes_below(500)` with a vector too.
