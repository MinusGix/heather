---
title: e? leaves the function with None or Err, and let x <- o works for Option
status: closed
labels: [syntax, elaborator, library, lost-in-cutover]
area: language
milestone: [lang-sequencing]
created: 2026-12-24
updated: 2026-12-24
---

`e?` takes the value out of an `Option` or a `Result`, or leaves the function with the
`None` or the `Err`. K1 parses it and refuses it:

```heather
import std::core; import std::num; import std::data;
fn next(o: Option<Nat>) → Option<Nat> { let x := o?; Some(x + 1) }
```

```
error: unsupported expression
```

The other spelling is close. `let x <- o; Some(x + 1)` fails with "type mismatch", because the
library has no `Option::bind`. With this line in the file it checks:

```heather
fn Option::bind<A, B>(o: Option<A>, k: A → Option<B>) → Option<B> { match o { Some(a) => k(a), None => None } }
```

`Option::and_then` in `lib/std/core/option.hthr` is the same function under another name.

## Wanted

- `Option::bind` and `Result::bind` in the library, with their three laws, and one name for each
  function (`and_then` or `bind`, not both).
- A message for `<-` at a type that has no `bind`: it names the type and the function it looked for.
- `e?` in a function or lambda that returns an `Option` or a `Result`. The success is written out,
  `Some(x + 1)`, as in Rust.
- `o.ok_or(e)?` to turn a missing value into an error.
- The compiler reads it. The term is an ordinary `match`, so nothing new should be needed.

The old rules are in `docs/language/result-propagation-design.md`, and the old library used `?` about 30 times.
`?` inside a loop needs the early exit of [[pure-imperative-statements]]. `f?(x)` for a
missing proof is [[guarded-to-option-adapter]].

## From the audit of 2026-12-24

- Eight files of the old library used `e?`.

## Done when (all of it is)

`next` above checks as written, in both spellings, and `by read` compiles a function that uses `?`.

## From merged issues

- [[result-propagation-dependent-motives]]: If a `match` has a written result type and its branches use `?`, that type is about the value of the branches, not about the `Option` around it. The old parser refused the case and proposed a helper function.

## What a second draft found

The session on `claude/blissful-goodall-qb1x8u` had begun the same and stopped. Its cases ran against `c5b8da96b` of `claude/early-return`. All but these work there:

- **A `while` with two variables that can be left is refused.** With one variable it works.

  ```heather
  fn odd_sum(n: Nat) → Nat {
      var i := 0;
      var s := 0;
      while i < n {
          i := i + 1;
          if i = 2 { continue; }
          s := s + i;
      }
      s
  }
  ```

  ```
  expected: … -> Leaving::<Lower::<…>(|y| n - y.fst, x), ?5>
     found: … -> Leaving::<Lower::<…>(|y| n - y.fst, (x.fst, x.snd)), …>
  ```

  The type of the round speaks of the pair of the variables, and the library of the state. They are equal by eta, which the solver doesn't try here. In the draft `library_loop` puts the state itself into that type before it calls `known_call`.

- **`by read` makes code for none of these loops.** The reader itself needs no change, only the library:
  - *`while`, and `for` with a number:* "the next state of this loop isn't written out". `Pass::of` hands on `Again(next)` with a variable `next`. In the draft it is written out, `Again(Lower::mk(state, …))`, and then the reader sees a tree of ways to go on and to leave, and makes one jump for each.
  - *`for x in xs` over a buffer:* it needs what `Loop::each` has in `lib/native/forms.hthr`, two registered theorems: `each_until(body, done)` over `xs` is `count_until(len(xs), λ i s h => body(at(xs, i, h), s), done)`, and `count_until` is `count_by_until` with a word. The first follows from `drop_here` and `drop_all` in `lib/std/data/list/loop.hthr`, as `each_from` there does.

  With both, `find` on a `List<u8>` with `return Some(i)` in the loop became a loop with one load and one test for the byte.

**Another way to say what a loop gives.** On that branch a loop gives `Stay(state)` or `Leave(answer)`, and the function matches on it. The draft let the loop give *the answer of the function*, and what follows the loop is its end:

```heather
fn find::loop(c) := Loop::each_until(λ a i => if a = c { Stop(Some(i)) } else { Next(i + 1) }, λ i => None)
find(xs, c) = Loop::run(find::loop(c), (xs, 0))          // no match around it
```

Then a theorem has one `Q`, about the answer, and no word about `Stay` and `Leave`: "if each round keeps `I` or leaves with an answer that `Q` is true of, and `Q` is true of what follows the loop, then `Q(find(xs, c))`". `find_nat::finds` in `leave.hthr` would lose its `match e: Loop::run(…)`.

*The price:* what follows the loop is inside of `find::loop`, with any loops there. So those have to be declared first. It can't be done if what follows calls the function itself, or if there is a `break` too, as it would be written twice. Then the draft fell back to the `match`. Two shapes are more to explain than one, so the way of the branch is a fair choice as well. A rule in the library can give the same theorem for it, by asking for `Q` of the whole `match`.

## Log

- 2026-12-24: Closed. `e?`, `return`, `break` and `continue` are built (`crates/elab-v2-arena/src/leave.rs`, `Loop::*_until` in `lib/std/core/loop.hthr` and `range.hthr`), and so is what the second
  draft found: a `while` with several variables, and code for all of these loops (`lib/native/examples/leaving.hthr`). `Option::and_then` and `Result::and_then` are `bind` now, with
  `bind_ret_l`, `bind_ret_r` and `bind_assoc`, and `<-` at a type without `bind` names what it looked for. The tests are `crates/k1-cli/tests/leave.hthr` and `leave.rs`.
  Left open: the loop gives `Stay` or `Leave`, and not the answer of the function. A rule for the `match` around it can hide that ([[proofs-that-follow-the-program]]).
- 2026-12-24: Checked as a whole on f32e16665: `lib/` from an empty cache with `--deny-axioms` (k1 2563, c0 1938, std 35008, x86 26371, native 33408 declarations), and `scripts/test` with 1275 passed, 0 failed, 12 ignored, lints passed.
