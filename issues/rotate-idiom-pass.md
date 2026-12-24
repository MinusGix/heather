---
title: Turn two shifts and an or into one rotate
status: closed
labels: [native, compiler, function-ir, x86, lost-in-cutover]
area: heather-in-heather
milestone: [nc-optimizer]
created: 2026-11-10
updated: 2026-12-24
---

Heather's source has no rotate for `u32` and `u64` that the compiler knows, so people write two shifts:

```
fn turn(x: u32) → u32 { (x >> 6) | (x << 26) }
fn turn::native → Native(turn) { by read }
```

This compiles today, to 12 bytes: two shifts, a copy and an `or`. It should be one `ror`. SHA-256 has six rotates in each round. In the old
compiler each rotate in SHA-512 cost five instructions.

- The rule is a theorem: for `0 < k < w`, `(x >> k) | (x << (w - k))` is the rotate by `k`. The other order of the `or`, `+` and `⊕`
  instead of it, and a rotate to the left are the same rule. So is the form with a variable count,
  `(x >> k) | (x << (64 - k))`, when `k` is at most the width.
- It has to work after other rules have changed the shifts, for example when `x` is itself `y >> 3`.
- It must *not* fire when the counts don't add up to the width, or when `x` was made wider first.

[[x86-narrow-and-rotate-forms]] owns the instruction and the operation in `lib/native/op.hthr`. This issue is the rule, and a good first user of
[[optimizer-rules-as-theorems]].

## Done when

`turn` is one `ror`, and `(x >> 6) | (x << 25)` stays two shifts.

Worth reusing: `rotate_right_of_shifts` and its neighbours in
`git show legacy-final-2026-12:lib/native/function_ir/function_ir.hthr`.

The text before the move to K1: `git show legacy-final-2026-12:issues/rotate-idiom-pass.md`.

## Log

- 2026-12-24: Done. `turn` is one `ror`, with `|` or `⊕`, for the library's `rotr` and `rotl` by a constant, and after other rules have changed the shifts. `(x >> 6) | (x << 25)` stays two shifts, and so does a word that was made wider first. `lib/native/examples/turning.hthr` shows these. With `+` it stays too, since the library has no theorem yet that adding words without common bits is `|`. Counts that aren't known are in [[x86-narrow-and-rotate-forms]].
