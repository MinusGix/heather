---
title: Make code equality read NatLit as its unary spelling (recursor β on box n breaks subject reduction)
status: closed
labels: [kernel,soundness]
area: kernel
created: 2026-12-07
updated: 2026-12-24
---

`Term::NatLit(n)` is "a compact spelling of `Succ^n(Zero)` whose one-step
view is `Succ(NatLit(n - 1))`" (`crates/kernel/DESIGN.md`, "Numerals of any
size"). Three parts of the kernel disagree about that inside a `box`:

- the checker admits `NatLit` in a box payload (unlike `VecLit`/`VecItems`);
- the term recursor (`ElimCodeTm`) reads `box NatLit(n)` through the one-step
  view: `tm_succ` fires on `n > 0` with the sub-code `box NatLit(n - 1)`,
  `tm_zero` on `0`;
- conversion at `□` is syntactic equality of the payloads (`code_eq` in
  `crates/kernel/src/conv.rs`, `==` via `SharedEq for Term` in
  `crates/kernel/src/syntax_eq.rs`), which tells `NatLit(1)` from
  `Succ(Zero)` (`fast_ne` compares discriminants) and `NatLit(0)` from
  `Zero`.

Consequences, both with `check_term` on hand-built terms:

1. Subject reduction fails. With the identity recursor at motive
   `M(x) := Id(□(· ⊢ Nat); x; x)`, the redex on `box 1` checks at
   `Id(□Nat; box 1; box 1)` and its reduct does not: the `tm_succ` branch
   speaks of `box (succ u)`, i.e. `box Succ(NatLit(0))`, which is not `==`
   `box NatLit(1)`.
2. A closed term proves `Id(□(· ⊢ Nat); box 1; box (succ 0))` (`snd` of the
   Σ-motive identity recursor at `box 1`, whose first component computes to
   `box (succ 0)`), an equation `refl` does not prove.

No route to `False` was found: nothing in the kernel turns conversion's
refusal of the pair into a proof of inequality, and both eliminators of `□`
(`letbox`, the recursors) read the two spellings alike. It is still a broken
invariant under the modal fragment (a reduct is not at its redex's type, and
closed canonical forms at `□` are not unique), in the part of the kernel
where the last route to `False` was found
([[checked-lambda-domain-skips-code-layer]]).

Fix directions:

- **Equality on code reads the literal as its spelling.** `code_eq` (or
  `SharedEq for Term` itself) identifies `NatLit(n)` with `Succ^n(Zero)` and
  `Succ^k(NatLit(n))` with `NatLit(n + k)`, by comparing against the compact
  form so a large literal is never expanded. This matches DESIGN.md and
  keeps every existing quote valid. `SharedEq` is the hot path of the whole
  kernel (`fast_ne`, `is_leaf_eq`, the `Rc` head check, `PairMemo`), so the
  change wants care: a `Succ`/`Zero`/`NatLit` cross-case in `fast_ne` and
  `shared_eq`, and a look at what else keys on `==` of terms (the head's
  `could_be_equal`, interning by pointer, memo tables).
- Refuse `NatLit` in a box payload. Small, but quotes with numerals are
  common and a large literal has no other closed spelling.
- Stop the recursor from firing on `NatLit`. Trades the subject-reduction
  failure for a stuck closed term.

The first is the one that makes the three parts agree with DESIGN.md.

Tests: `crates/kernel/tests/modal_fragment.rs`,
`recursor_on_a_numeral_literal_in_code_preserves_its_type` and
`a_numeral_literal_in_code_is_its_unary_spelling`, `#[ignore]`d until this
closes (both fail today; both are stated so that any of the three fixes
passes them).

Found by [[kernel-soundness-review]].

## Log

- 2026-12-24: Closed: this can't come up any more. K1 has no quoted code, so nothing can tell a literal from its successors. docs/kernel/k1-spec.md §2. Literals and successors check as equal, run on 2026-12-24
