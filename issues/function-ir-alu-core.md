---
title: Grow FunctionIR from Add into a useful fixed-width ALU core
status: closed
labels: [compiler,function-ir,semantics,bitvec,x86]
area: heather-in-heather
created: 2026-08-31
updated: 2026-12-24
---

After the Add-DAG lowering path is executable, extend the official pure
FunctionIR operation family with the smallest set that supports meaningful
straight-line programs: constants, bitwise operations, shifts, and signed or
unsigned comparisons where interpretation changes semantics.

Ordinary addition remains `Add`: signedness belongs to interpreting operations
such as comparison, division, and right shift, not to the BitVec value type.
Each operation must define its signature and graph semantics before gaining a
lowering rule. Use the second operation family to decide how much of the
operation-signature boundary should become generic; do not pre-build a dialect
framework without a concrete consumer.

## Acceptance

- Constants and a representative bitwise, shift, and comparison operation
  validate and denote at more than one width.
- The x86 generator selects and certifies representative mixed-operation DAGs.
- Width and signedness mistakes are rejected by compact validity generation.
- The design records any pressure toward multiple results, immediates, flags,
  or operation-family abstraction rather than hiding it in special cases.

## What it assumes from elsewhere

- **[[function-ir-x86-lowering-generator]]** supplies the executable lowering
  and certificate composition boundary that new operation rules extend.

## Progress, 2026-09-01

The official `Node` family now has fixed-width constants, modular add/subtract,
AND/OR/XOR, three immediate shifts, and signed and unsigned less-than. Compact
validity generation rejects width and comparison-result mistakes, and direct
semantic equations check at both 8 and 64 bits.

The first backend slice generalizes the former Add-only selector to 64-bit
register-register Add/Sub/AND/OR/XOR. A mixed DAG with two simultaneously live
subexpressions is selected, allocated, rendered, decoded by the x86 model, and
kernel-checked against `RegionHolds`. The reusable placement theorem uses
direct equality elimination: spelling the same substitution through generic
congruence and transitivity crossed the existing kernel fuel rail.

Constants now lower through full-width `MOV r64, imm64`, with per-instruction
layout replacing the old three-byte assumption. Signed and unsigned
comparisons now lower through distinct `CMP`/`SETcc` rules and expose an
explicit zero-extended representation for one-bit results. Immediate shifts
remain the final backend family owned by this umbrella; their x86 masked-count
legalization is tracked in [[function-ir-x86-shift-legalization]].

A 20-node/22-instruction version was also probed. Its generated check had not
finished after five minutes and was removed from the ordinary rail; the
selector itself is instantaneous. [[function-ir-x86-proof-scaling]] owns that
proof-composition wall rather than lowering the intended program-size target.

Backend follow-ons are split by the target boundary they introduce:
[[function-ir-x86-commutative-reuse]], [[function-ir-x86-constants]],
[[function-ir-x86-shift-legalization]], and
[[function-ir-x86-comparison-materialization]]. Direct compare-to-control
selection is owned by [[function-ir-x86-fused-compare-branch]]. This issue
remains the semantic umbrella rather than accumulating their encoding and
allocation details.

## Log

- 2026-10-31: 2026-10-31: Pulled by `nh-front` (`docs/native/runtime-fn-setups-design.md` §7.1): the default setup's primitive table needs `Mul`, `UDiv` and `URem` nodes (the decimal formatter as a `runtime fn`, hashing), each with its node equation for the setup's once-proof.

**2026-11-02.** The `runtime fn` default setup's lowering
(`lib/native/runtime/rt_lower.hthr`) refuses `rt`'s `Zext` for want of a node:
a `Move` reads its source at the wider width, which says nothing of the
narrow value. A zero-extend (and truncate) node with its equation would let
`Tm::lower_sound` cover it like the other primitives.
- 2026-11-05: gardener: cites a file it shares with [[runtime-default-setup-soundness]] (`lib/native/runtime/rt_lower.hthr`).
- 2026-11-07: the node exists: `Resize(from, to, output, source)`, valued
  `ofNat(values(from, source).toNat())` at every width (a zero extension or a
  truncation, `BitVec::ofNat_toNat_zero_extend` / `_truncate`), and
  `Tm::lower_sound` covers `Zext`, `Trunc` and the immediate shifts
  ([[runtime-default-setup-soundness]], design §16.12). No x86 rule yet: S4
  refuses `Resize` as it refuses shifts, and the memory-resident leaf treats
  it as never wide. Its x86 rule (`MOVZX`, or `AND` with a mask, at 64) is
  this issue's.
- 2026-11-09: 2026-11-09: each instruction form added to the encoder costs a decoder round-trip induction today; combinators proved once are filed as [[codec-round-trips]] (docs/surveys/native-mathematics-survey.md §8).
- 2026-12-24: Closed: done. Constants, bitwise operations, shifts and comparisons at 8 to 64 bits are read and compiled. lib/native/op.hthr; lib/native/examples/operations.hthr
