# K0 ↔ K1 ↔ K1-arena

Run `cargo test -p heather-k1-k0-check`. Each fixture has an expected
outcome. K0 checks translated declarations. K1 and the arena independently
replay the same K1 v1 bytes. Wire, translation and depth errors fail the test.
The 43 tests cover 46 matching outcomes (27 accepts, 18 type rejections,
one fuel exhaustion) and one explicit conversion difference.

## Shared rules and boundaries

All three use de Bruijn locals, absolute globals, strict non-cumulative
universes, β/ι/δ conversion, Π/Σ/Unit η and compact Nat literals.
Id is proof-relevant. J varies the endpoint and path together. Neither K
nor UIP follows by conversion. SEq, SEmpty and Squash are proof-irrelevant.
SEq has no J, and Squash elimination keeps its result squashed except for
the special extraction of Empty.

**Ordinary Empty differs.** Under `x y : Empty`, K0 rejects
`refl x : Id Empty x y`. Both K1 checkers accept it because their
type-directed conversion equates all inhabitants of Empty.
`empty_conversion_delta` pins that outcome separately.

- **K0** is the anchor for the Lean ZFSet model. It has closed u64 levels,
  optional level bounds and primitive sums, W and Wf. The tests use its
  Rust checker with default level policy. They establish finite agreement,
  not a transfer of the model to K1.
- **K1** adds symbolic max/offset levels, checked opaque definitions,
  nominal inductive blocks and coinductive declarations. Its reference
  implementation uses shared expression trees. Nominal rules and K0's
  extra primitives are outside this comparison.
- **K1-arena** implements K1 with flat 24-byte nodes and arena-local IDs.
  No semantic difference from K1 is expected here. Both replays meter
  the file and stop on error. K0 meters each declaration, skips exhausted
  entries and blocks dependents. Costs differ, so only zero fuel is compared.

## Translation

K0 receives one concrete universe instance per global per run. K1 checks
the polymorphic definition and its use. Pairs require an explicit Σ annotation
which splits into K0's two type fields. Motives and branches are lifted and
applied to fresh variables under K0's implicit binders, preserving domain checks.
K0 has no opacity flag. The harness first verifies the theorem body, then
replays its signature as a bodyless assumption for the consumer only.
A transparent control checks that unfolding changes the result.
