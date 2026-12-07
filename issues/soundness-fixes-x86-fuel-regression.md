---
title: Recover the fuel the kernel soundness fixes cost lib/std/arch/x86_64 (decode proofs run OutOfFuel)
status: open
labels: [kernel,performance]
area: kernel
created: 2026-12-07
updated: 2026-12-07
---

With the three fixes of [[kernel-soundness-review]] in, the plain
`scripts/test` lane stops at `semantic_x86_warmup::x86_semantic_prefix_is_ready`:
`lib/std/arch/x86_64/x86_64.hthr` no longer checks inside its fuel.

```
the kernel rejected `decode_alu32_ri32_complete`: OutOfFuel
the kernel rejected `decode_shift32_complete`: OutOfFuel
the kernel rejected `decode_unary32_complete`: OutOfFuel
the kernel rejected `decode_byte8_rr_complete`: OutOfFuel
the kernel rejected `decode_cmp_r8i_complete`: OutOfFuel
the kernel rejected `decode_imul32_ri_complete`: OutOfFuel
the kernel rejected `erase_normal_commute`: OutOfFuel
    (… the proof is right, but checks only with up to 8 times the budget)
```

(and the `unbound name` errors that follow from those declarations being
missing). The run stopped there, so later library modules and the rest of
the suite have not been seen under the fixes. The kernel's own suites pass
(`-p heather-kernel-lib --lib`, `-p heather-kernel`).

Which fix costs the fuel is **not yet measured**; the bisection was cut
short. In order of suspicion:

1. [[conv-verdict-memo-crosses-scopes]]: the verdict memo's key now carries
   `Env::scope_id`, and every `push_entry` / `push_tele` / `in_ctx` takes a
   fresh id, so a pair compared again under a re-pushed binder (the same
   closures, the same binder type) no longer hits. The `decode_*_complete`
   goals are conversion-heavy case trees, which is that shape.
2. [[transducer-dependent-state-enumeration]]: a fold whose walks disagree
   on a state enumeration is no longer accelerated. If a byte decoder's fold
   has a dependent state type, it now runs as the fold it is.
3. [[checked-lambda-domain-skips-code-layer]]: a checked λ inside a `box`
   judges its domain again. Unlikely here; these goals have no quotes.

How to tell: build `heather` three times with one fix reverted each (or
behind a temporary switch) and run
`heather check --limits dev --cache --only x86_64::decode_unary32_complete lib/std/arch/x86_64/x86_64.hthr`.

Fix direction for (1), keeping the soundness argument: the key needs *a
name for the scope's Γ*, not a fresh id per push. Make the id structural
for `push_entry`: intern `(parent scope id, entry type closure identity,
level)` in the arena, so two pushes of one type under one scope are one
scope and share verdicts, while two pushes of different types (the case
that proved `False`) stay apart. The entry type's identity must be the
closure's (arena address plus its environment), not the syntax pointer
alone, for the same reason the memo needed the scope. The verdict is then
still "a fact about a pair in one Γ".

Do not restore the hits by dropping the scope from the key for some class
of pairs without an argument that the class's verdict is independent of the
binder types above it: the irrelevance arms make "equal" depend on the type
with no trace in the terms.
