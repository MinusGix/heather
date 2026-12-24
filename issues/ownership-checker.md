---
title: Check that a buffer isn't read after it was changed, and say where it was
status: open
labels: [ownership, library, lost-in-cutover]
area: heather-in-heather
milestone: [nc-ownership]
created: 2026-11-25
updated: 2026-12-24
---

A Heather function that changes a list returns a new list. Compiled code should
write over the old one instead. That is right only when nobody reads the old list
again, and today nobody checks it.

```heather
fn first_then(xs: List<u8>, h: 0 < len(xs)) → Pair<List<u8>, List<u8>> {
    let mut ys = xs;
    ys[0] := 7;
    (xs, ys)
}
```

`by read` accepts this function. The machine stage then answers `ok = false`,
with no name, no line and no reason. A buffer parameter also has to stay in one
place, so nothing can grow, and a call of another compiled routine isn't compiled at all.

## What should happen

[The design for ownership](../docs/language/ownership-k1-design.md) says it in full, and
[`owning.hthr`](../examples/compiler-sketch/owning.hthr) has a proved sketch.

- Signatures are ordinary. `xs: List<u8>` is only read, `xs: &mut List<u8>` is lent
  and comes back, and `xs: own List<u8>` is given away. There is no `owned fn`.
- A program that passes writes in place and touches nothing that wasn't lent. This
  is a theorem about the check.
- A refusal names two places: the use, and the change that came before it. Nothing
  is ever copied silently (Minus, 2026-11-24).
- A value that is lent for reading may be used many times, also twice in one call.

## Rules that the old check taught

- **Both arms of an `if`** must leave each buffer in the same state, and the code
  after the `if` must go on working. An arm may write while the other doesn't.
- **The usual guard** is a test on the buffer's own length. The check has to accept
  `if i < len(xs) { xs[i] := 0; }`, and a write owes its bound.
- **The cost must be linear.** A name is looked up in a map, not in a list, and a
  chain of `if`s must not double the work at each one.
- **No case may be trusted because it is empty.** Calls below depth zero once made a
  false statement provable. Here no code means no run.
- The bugs of the old check are a table in the design (§8), with the theorem that
  tests each one. Three of them are still open there: two equal stores merged into
  one, element widths, and `f(&mut xs[i], &mut i)`.

## Done when

Steps 1 to 4 of the design's §10: the check is in the compiler with its theorem,
two buffers that swap roles compile, a sort that calls `swap` compiles, and the
refusals of the design's §2 look as they do there, tested from the command line.

## What it assumes from elsewhere

- **[[native-reader-one-loop-for-all-values]]** makes the reader read each loop once.
- **[[lending-in-k1]]** owns `&mut xs[i]`, **[[rt-several-written-spans]]** owns parts of a buffer.
- **[[arena-handles-push-and-new-vec]]** owns buffers that grow.

The old checker is `git show legacy-final-2026-12:lib/lang/ownership/checker.hthr`, and
its theorems are `check_sound`, `placement_sound` and `ownership_end_to_end`.

The text before the move to K1: `git show legacy-final-2026-12:issues/ownership-checker.md`.

## From merged issues

- [[unique-fact]]: A buffer whose old name is never read again must be updated in place without any mark in the source. The check finds that itself (the need of `unique-fact`).
- [[ownership-discipline-over-code]]: What Minus asked for, and the design keeps: the check is a decidable test over the program's code with one theorem about it, it is never in the kernel (2026-08-11), its rules lean on Rust's (2026-10-31), and a value that can't be updated in place is a refusal and never a copy (2026-11-24).

## Log

- 2026-12-24: examples/compiler-sketch/owning.hthr does not check on master db6b9db4a: "missing arm" at line 70, since Ty has a fourth case, thing(k: Lent). A thing has no number that means it, and the sketch keeps every value as a number, so the arm is not one line. No test reads this file: front_door reads only meaning.hthr and lanes.hthr of the folder.
