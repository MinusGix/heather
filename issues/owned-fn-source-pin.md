---
title: Extend checked source agreement to every owned function
status: closed
labels: [ownership,native,soundness,metaprogramming]
area: heather-in-heather
milestone: [nh-ownership]
created: 2026-12-12
updated: 2026-12-24
---

`compile-owned` proves `EndToEnd` about the reflected program. The
reflector in `lib/lang/ownership/owned.hthr` runs outside the proof.
`Prog::Pinned` in `verdict.hthr` connects the specification world to
each reflected `Func`'s own `denote`.

The [source pin interface](../docs/native/owned-native-cli.md#2-the-certificate)
adds an opt-in theorem connecting this meaning to a Heather source call.
For an unpinned function, a source theorem such as `Regex::native_accepts`
about `regex_run` still relies on the reflector for the step to machine
code. A changed fallback or dropped write-back can preserve the reflected
program's type and invalidate that step.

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

Every `owned fn` publishes an agreement theorem, or its certificate
carries one. It relates the source arguments, result and every written
parameter to the reflected entry on all legal inputs. Source and reflected
terms can agree by conversion or use a proved lemma, as in [[ownership-pin-after-join]].
The compiler composes the result with `EndToEnd`. Keep a refusal test for
a guarded read whose fallback differs from the source.

Until then, distinguish the reflected program's meaning from the
source call. For a handwritten pin, the claimed equality is relative to
its declared argument and result encoders.

## Loops without an unfolding equation

The direct segment-tree queries carry one accumulator through two
conditional updates. Both `segtree_sum_query::run::unfold` and
`segtree_min_query::run::unfold` are unavailable. The lifted name
reports a missing member. Reproducing the sum loop as an ordinary
`decreases f.toNat()` function exposes the earlier refusal. Its generated
`#ext` companion cannot infer the receiver type of a `value` projection
after the conditional joins. The elaborator skips the remaining
companions in that case. The two-accumulator polymorphic loop does have
an unfolding equation.

To reproduce, make the active arm of a recursive function take a list,
two word indices, a word accumulator and a word budget. In the arm with
positive fuel and ordered indices, use mutable copies of the indices
and accumulator, copy both `if` statements from `segtree_sum_query`, and
recur with the halved indices, updated accumulator and `f - 1`. Return
the four state fields on either exit. Request the ordinary function's
`::unfold` to see the `#ext` diagnostic.

The [segment-tree generator](../lib/lang/ownership/owned_pin_segment.hthr)
uses `::run::rec` and `::run::body` for these direct queries. Each recursive
call decrements a nonzero word. Its old measure therefore equals the
successor of the new one, and `Nat::le_unique` equates the proofs of
that bound. This supplies the needed one-step equation without changing
the source or assuming a general unfolding rule.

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
- 2026-12-15: All supported generators now emit a typed `f::PinInput`, `f::pin_args`,
  `f::pin_result` and a universally checked `f::pin(a)`. The CLI composes
  that equality with the optimized certificate and supported public
  adapters. The tests in `lib/_tests/lang/ownership/owned_pin*_tests.hthr`
  expand the encoders to source expressions. They cover inferred and
  explicit folds and updates, a three-accumulator loop, packed reads, flat
  rings, slot maps, sparse sets and BitTree. Rejection cases include a
  dropped second write-back, a stale-handle fallback and swapped search
  directions. General call graphs, arbitrary loop bodies and automatic
  source coverage outside these idioms remain open.
- 2026-12-15: The pin_cursor generator now checks a separate cursor and slice, two inlined polymorphic pushes, two flattened record pushes and two flattened lookups. The signed inputs project through SInt(64).bits. The cursor tests unfold every argument and result, reject a stale cursor and reject a dropped slice write-back.
- 2026-12-15: The shared budget_entry proof in owned_pin_budget checks a lifted loop with arbitrary state and early exit by induction on its word budget. Fenwick point update, prefix sum and lower bound now have generated pins. Tests check all three against their source calls, typed nonempty inputs, a lost mutation and a dropped accumulator.
- 2026-12-15: Added boundary cases showing how empty input types, ill-coded arguments and reflected-only results can satisfy a handwritten pin. Checked concrete input witnesses for 24 linked signatures in owned_pin_witness_tests, all three Fenwick signatures in owned_pin_fenwick_tests, and four inferred forms in owned_pin_auto_tests. Entry conditions for machine calls remain separate.
- 2026-12-15: Eytzinger lower bound and membership reuse the budget induction. The shared call lemma plugs a constant callee into the actual entry and checks that it agrees with every callee world on the exact arguments. This also replaces the three hand-modeled Fenwick caller continuations. Tests distinguish the two result projections and reject a changed child and changed query.
- 2026-12-15: The budget proof now works over each program schema and checks the recursive edge for arbitrary callee worlds. Three polymorphic Eytzinger wrappers instantiate the comparison and default dictionaries at u32, u64 and SInt(64). The tests expand each encoder, check concrete inputs and outputs, and reject unsigned order on a negative root and widening a narrow query.
- 2026-12-15: The reusable WordElements and Combine laws carry list encoding, reads, writes, lengths and operand order through all ten segment-tree exports. The tests state each theorem at the direct source call, supply a concrete input satisfying Inv and its expected result, and catch a missing root update, a dropped right accumulator and a swapped combine operation. The direct queries use the bounded recursor argument above.
- 2026-12-16: All 83 linked owned exports have checked public System V source equations and closed SpecTotal preconditions. CC and CutSat account for 110 reflected routines, with six checked source-order corrections in CutSat. Independent source clients include full-buffer checks and intentionally stale answers. get_both now returns a whole borrowed record address through the same pin path as windows, including a mixed window/record projection and a wrong-root refusal. The general encoder-coverage problem remains open.
- 2026-12-16: A source function can ignore y. In the adversarial example keep(x, y, z) = x, an encoder passing [x, z, z] still proves the same leaf_world equation at [x, y, z], even with Inv. Require direct equality of each declared encoding and an independent input and output list, plus admission, before using that equation as a coverage witness.
- 2026-12-16: The generator derives paired updates and short-circuit returns from their shared failure values. All 42 CC and 68 CutSat routines regenerate without comparison-order overrides. Two dependent loop branches and one large call proof still need hints. The linked coverage check requires one exact 64-bit length bound per encoded sequence and rejects unrelated or impossible premises.
- 2026-12-24: Closed: done. Every function that by read takes comes with the theorem that the code returns what it returns. lib/native/program.hthr; docs/native/compiler-design.md §7; crates/k1-cli/tests/native_read.rs
