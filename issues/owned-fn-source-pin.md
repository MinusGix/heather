---
title: owned fn: nothing proves the reflected program is the source function
status: open
labels: [ownership,native,soundness,metaprogramming]
area: heather-in-heather
milestone: [nh-ownership]
created: 2026-12-12
updated: 2026-12-15
---

`compile-owned`'s certificate (`EndToEnd`, `crates/cli/src/owned.rs`) is about
the **reflected program**. Its `{p}_fs()` literal, at `spec_world`, is each
reflected `Func`'s own `denote`. No generated theorem states that this program
means what the Heather source function computes. The reflector
(`lib/lang/ownership/owned.hthr`) is a `Tac` generator outside the proof, and
`Prog::Pinned` (`verdict.hthr`) ties the spec world to the IR's own `denote`,
not to the source.

So a theorem proved about an `owned fn`'s source, e.g.
`Regex::native_accepts` about `regex_run` (`lib/std/text/regex/regex_native.hthr`),
reaches the machine code only through the untrusted reflector. A reflector
bug, such as reading `xs.nth(i).unwrap_or(d)` with the wrong default or
dropping a write-back, would leave both theorems true and the binary wrong.
`docs/native/owned-native-cli.md` (the `<p>_end_to_end` bullet) calls what `EndToEnd` reaches "the
source function's meaning". That phrase means the reflected program's
meaning, and a reader can easily take it for the Heather function.

## What exists

- The design: pins by conversion through `Func::then` (`body.hthr`: "a pin
  reads the meaning back through a native continuation at the source's
  result type … so every pin is `refl`"), with hand-written pins in
  `lib/_tests/lang/ownership/body_tests.hthr` (`get_x_pin` and a negative
  control).
- [[ownership-pin-after-join]]: work on making the meaning's shape match the
  source's (a join binds its outputs, §20.3).
- `runtime fn` checks its reflection (`reflects_as`: "rt: the reflection
  differs").

## Done when

Every `owned fn` publishes `name::pin` (or the certificate carries it): for
all arguments, the source function's answer is the reflected program's
meaning read back at the source's types, by conversion where the shapes
match and by a stated lemma per idiom where they do not. The guarded read's
`Join` against `nth(i).unwrap_or(d)` is the first idiom needing a lemma,
because a `convoy` on `i < len` is not a conversion of `unwrap_or` at a
symbolic `i`. `EndToEnd` composed with the pin is then a theorem about the
source function. A negative control: a reflector that swaps a guarded
read's default is refused.

## Until then

Docs and certificates should say "the reflected program's meaning" where
they now say the source's.

## Log

### 2026-12-15

The opt-in generators `pin_read` and `pin_write` in
`lib/lang/ownership/owned_pin.hthr` now check the guarded read and write
idioms for `List<u64>`. The tests in `lib/_tests/lang/ownership/owned_pin_tests.hthr`
compose them with the machine and direct System V theorems and reject
a changed fallback and a changed stored word. General generation for
arbitrary reflected bodies and automatic inclusion in certificates remain open.

The opt-in `pin_foldl` generator in `lib/lang/ownership/owned_pin_loop.hthr`
handles a lifted loop accumulating a `u64` over `List<u64>`. It uses
`SpecTotal` to unfold the entry call and recursive edges and proves
agreement by induction on the remaining elements. The tests check the
checksum through `PinnedSysvEntry`, a product with seed one and refusals
for a different operator or seed. The CLI integration checks the checksum
against the emitted optimized certificate. Mutable loops and general
call graphs remain open.
- 2026-12-15: Added pin_updates for indexed writes from a list of u64 keys into a mutable list. The histogram_public proof reaches the direct symbol. Tests cover wrapping, repeated keys, bounds, a changed increment and a missing caller write-back. General mutation and automatic composition in the CLI remain open.
