---
title: heather eval runs out of fuel printing a computed list mapped through BitVec::ofNat
status: closed
labels: [eval,bitvec]
area: infrastructure
milestone: [none]
created: 2026-12-12
updated: 2026-12-23
---

Found by [[regex-dfa-compiler]] (2026-12-12), getting a table's layout out
for a C driver.

`heather eval` prints a list of words built by mapping `BitVec::ofNat` over
a computed list only for small lists. With `regex_native.hthr`'s hex table
(`[0-9a-f]+`, 3 states; probe module importing `regex_native`):

| term | eval |
|---|---|
| `hex_table().flat()` (24 `Nat`s) | prints at once |
| `hex_table().row_cells(0).map(λ (x: Nat) => (BitVec::ofNat(x): u64))` (6 words) | prints |
| the 24 numbers written as a literal list, `.map(… ofNat …)` | prints |
| `hex_table().flat().map(λ (x: Nat) => (BitVec::ofNat(x): u64))` (`Table::words`) | `evaluation ran out of fuel`, also at `--limit 100000000` |
| the same list folded, `.foldl(λ a b => a + b.toNat(), 0)` | answers 205 in about 2 s |

So the values are cheap to compute and the cost is in producing the printed
list: each element `ofNat(x)` with `x` an unevaluated computation over the
table appears to be re-forced per bit (or per element of a shared prefix),
where a fold forces each `x` once. The kernel has no trouble: `refl` checks
`regex_run(hex_table().class_words(), hex_table().words(), …) = 1`.

Workaround used: print the `Nat` layout (`Table::flat`, `Table::classes`)
and convert outside.

## Scope

- Find where `eval`'s printer (or the untrusted evaluator behind it,
  `crates/run`) loses sharing for a list whose elements are `ofNat` of
  thunks, and force each element's argument once.
- A regression probe in `crates/cli/tests/eval.rs` at a computed list of a
  few dozen words.

## Log

- 2026-12-23: Closed: merged into [[heather-eval]]. The command is gone; the lesson about sharing is kept
