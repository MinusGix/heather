---
title: bv_decide: share equal subcircuits in the bit-blaster
status: closed
labels: [bitvec,solver,tactics,perf]
area: tactics
created: 2026-11-17
updated: 2026-12-22
---

`Circ::and` (`lib/std/tactic/bitblast.hthr`) builds a new gate every time it is asked, so two spellings of one word (`x + y`, `y + x`; the program's mask-and-shift and the decoder's `concat`) blast to two different circuits and the solver must prove them equal. Hash-cons the and-gates, with each gate's two inputs in a fixed order, so a gate asked for again is the one already built: `x + y = y + x` is then one literal compared with itself, with no proof steps, and an equivalence keeps only the part that really differs.

The growth invariant `Circ::Makes` still holds: a gate found again computes the same `and` in every circuit grown from the one that built it. The lookup table is part of the circuit (a `NatMap` keyed by the pair).

Parent: [[lrat-certified-bitvector-decision]]. Design: `docs/tactics/bv-decide-design.md`.

## Log

- 2026-11-17: built gate-level hash-consing and set it aside (branch `bv-gate-table-experiment`, commits 5c2aaf4b and 8b642a4f). `Circ` carried a table from the ordered pair of input codes to the node, `Circ::Good` its invariant (`Circ::Shares`: every entry is a node of the circuit that is the and of its two inputs at every input), and `Circ::and` looked up before building; the proofs went through and 8-bit `x + y = y + x` needed 2 hints instead of 1497. But the kernel pays for every lookup and insertion while it builds the circuit inside a conversion: a 64-bit adder's circuit went from about 180k to 2.4M kernel steps (a nested `NatMap`; a `NatMap` keyed by the larger input with list rows was no better), past one conversion's budget, so every 64-bit claim failed. A `NatMap` update is several hundred kernel steps, about ten times a `push`.
  Most of what sharing bought now comes from [[bv-decide-normalize]]: commuted and reassociated spellings normalize to one expression before blasting. What is left is sharing a subexpression that occurs twice inside a claim the normalizer does not close (`x * y + x * y = (x * y) << 1` blasts the multiplier twice). Routes: a memo of blasted word subexpressions keyed by structural equality (a few entries per claim, so a list scan; the entry invariant is `Circ::MakesWord`'s), or the gate table built once in a staged obligation (the circuit as a literal) so that pieces do not rebuild it.
- 2026-11-17: A trie level now reads the key's low bit as `Nat::low_bit` defined two at a time like `half` (lib/std/num/nat.hthr, `low_bit_sub` keeps the old reading as a theorem), which the kernel runs on numerals in a few steps: a 30-bit key's set and get went from about 3000 kernel steps to about 2100, and bv_decide's proof checks lost a tenth to a third. Still several hundred steps per lookup, so the gate table stays set aside.
- 2026-12-05: A real claim that needs it: a lifted CMOVBE (`a < b ? a : b`, GCC -O2) reads ZF, `is_zero_bits(64, b - a)`, bit by bit, so the 64-bit subtractor is blasted once per bit (`PBit(64, BSub(…), k)` for every `k`); the kernel's evaluator ran out of memory at 8 GiB building those clauses. `bv_decide` now estimates the blast (`bv_cost_p`, after normalization) and declines past `bv_blast_budget` (8192 circuit bits; the largest existing probe is about 2300, this claim about 34000), and the Mode 1 negative control in `crates/cli/tests/native_lift_obj.rs` takes its witness from `counterexample.rs` instead. A memo of blasted word subexpressions (the route above) would let `bv_decide` decide it and name the witness itself.
- 2026-12-06: Progress made by [[bv-decide-const-mul-and-opaque-unfolding]] (`docs/tactics/bv-decide-design.md`, "Shared words"):
  - A reading that comes in over budget is read again with `share`. Each opened helper call becomes a def atom; a word met again through the memo also becomes a def atom, and its earlier occurrences are replaced by it (`bv_share_all`). Each definition becomes one hypothesis `t = b`, discharged by `refl`.
  - Handle ids are not stable across readings, so this sharing works within a single reading only. Read-backs are held once per atom (`bv_tails`, `bv_backs_from`); spelling them out per bridge cost cubic time in the number of atoms.
  - Status: `set_ctrl_byte(w, 2, b)` drops from 13,632 bits to under budget, but its LRAT pieces need up to 1.4× the kernel fuel, so the kernel check is slow. Kernel checking now limits these claims, not the bit count ([[bv-decide-literal-cost]]).
- 2026-12-22: Done in K1, by wire instead of by gate. If two operations read the same wires, in either order, the second one takes the first one's output (`lib/std/tactic/bv/share.hthr`, `shared` in `crates/elab-v2-arena/src/tactics/bv.rs`). The lookup happens in the elaborator, so the kernel doesn't pay for it. Sums also get one standard form (`sum.hthr`), so `x + y == y + x` and reassociated sums leave the solver one clause.
