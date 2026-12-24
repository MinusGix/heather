---
title: by decide finds the test that if finds
status: closed
labels: [proofs, ergonomics, diagnostics, lost-in-cutover]
area: tactics
milestone: [tac-general]
created: 2026-12-24
updated: 2026-12-24
---

`by decide` computes the answer of a closed question. It is the tactic that a newcomer tries first, and it gives up on easy ones (2026-12-24):

| Claim | `by decide` | |
|---|---|---|
| `¬(3 = 5)`, `[1, 2] = [1, 2]`, `∀ b: Bool, (b && true) = b` | proves it | |
| `7 < 40`, `7 < 100` | "decide failed: false or unsupported goal (Mismatch)" | `by omega` works |
| `Or<1 = 2, 3 <= 4>` | the same | `by ground()` works |
| `(3: u8) < 5` | the same | |

The message doesn't say which of the two it is, false or not supported.

`if` and `while` find a test through `Decide<P>`, which gives an answer and a proof. The old `decide` asked for the same instance, so a
test that a library had defined worked in proofs too. The one of today (`crates/k1-tactics/src/decide.rs`) never asks: it searches small numbers and
constructors to a fixed depth.

## Wanted

- `by decide` finds `Decide<P>` as `if P` does, computes the answer with the fast kernel, and uses the proof that comes with "yes".
- If the answer is "no", it says that the claim is false. If there is no instance, it names the part that has none.
- What it does for `∀` over `Bool` and small enums stays.

Which class it asks for is settled in [[decidable-relations-and-comparison]].

## Log

- 2026-12-24: Done: if its own search finds nothing, `by decide` runs the test of the `Decide` instance. It says whether the claim is false, depends on something unknown, or
  which part has no test (`proof_by_test` in `crates/elab-v2-arena/src/condition.rs`). All claims of the table check: `crates/k1-cli/tests/equality.hthr`.
