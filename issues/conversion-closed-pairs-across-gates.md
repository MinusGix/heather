---
title: The closed-pair table is one gate's: every declaration walks the module's large types once
status: closed
labels: [kernel,conversion,performance]
area: kernel
created: 2026-11-10
updated: 2026-12-24
---

[[conversion-closed-pair-memo]] keeps convertible closed pairs for one gate.
Every declaration of a module that mentions one large type still walks it
once: after that change, `Sigma` against `Sigma` in `lib/std/tactic/grind.hthr`
was 741 misses of about 0.7 ms, each declaration's first meeting of the same
type (numbers in that issue's log).

## What stands in the way

- **The keys are addresses.** A named code's body is one node for the
  process, but the spelling it is compared with is built again for each
  declaration, so a table that outlived a gate would not be hit. A key that
  is not an address means a structural identity for closed syntax: interning
  at construction or at image load, or a memoized structural hash with the
  authoritative `==` behind it (a hash alone must not decide a kernel
  verdict).
- **Ψ grows.** A pair of spellings that mention only constants is
  convertible in every extension of the signature it was judged in
  ([[psi-references-by-level]]), but not under another interface boundary,
  and not if either mentions a universe or global variable.
- **The counters are exact and worker-order-invariant today**
  (`scripts/timings`). A table shared across gates makes a declaration's
  cost depend on which were checked before it on that worker.

## Acceptance

- A measurement first: how many of a gate's distinct pairs are structurally
  a pair an earlier gate of the module judged.
- If built: the counters stay reproducible at width one, and the design
  note says what they mean at other widths.

## Log

- 2026-11-10: The first obstacle has a place to stand now. Since
  [[free-variable-bounds-in-the-node]] a syntax node carries a head the kernel
  fills on demand, with room for a word more. A memoized structural hash kept
  there (with `==` behind it, as this issue says a hash must have) is the key
  that is not an address. Not started; the measurement in Acceptance still
  comes first.
- 2026-11-10: A neighbouring idea measured and ruled out (2026-11-10, counting build, cold showcase at width one): keeping closed terms' *values* across the queries of a run, as this table keeps verdicts. The per-query closed-value memo (`ValueArena::memo_closed`) computes a closed thunk 650 K times a run over 108 K distinct bodies, so 85% of those evaluations repeat an earlier query's, and one body is evaluated 53 K times. But they are cheap: all of them together are 1.41 M of the machine's 31.7 M loop iterations, and the repeated part is 1.15 M (3.6%). A closed body is nearly always a constant or a reference that evaluates to a glued neutral in a transition or two. The evaluation the gate pays for is of open types, whose values depend on the query's scope. A longer-lived arena for closed values would not pay for its second lifetime.
- 2026-12-24: Closed: this can't come up any more. The large types were encodings; a declared type is a name now and compares by it. docs/kernel/k1-spec.md §3, docs/kernel/k1-fast-kernel-design.md §7
