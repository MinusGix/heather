---
title: Recover the fuel the kernel soundness fixes cost lib/std/arch/x86_64 (decode proofs run OutOfFuel)
status: closed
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

## Resolution (2026-12-07)

Bisected the three fixes in PR #967 (`a521633b3` `scope_id` in `tm_memo_key`,
`1140642a7` transducer `Walk::agrees_with`, `8830fec9a` checked-λ domain layer
check): suspect (1) (`a521633b3`, allocating a fresh `scope_id` on every
`Env::push_entry`) was 100% of the regression.

Implemented structural scope identity in `crates/kernel/src/value.rs`
(`ScopeTyKey`, `TyClo::scope_key`, `ValueArena::push_scope_id`),
`crates/kernel/src/conv.rs` (`Env::push_entry`, `Env::scope_at`,
`Env::pending_scope_id`), and `crates/kernel/src/conv/dom/values.rs`
(`Values::tm_memo_key`):

- `ValueArena::push_scope_id(parent, vty, level)` interns
  `(parent_scope_id, vty.scope_key(), level)` so re-entering the same binder
  type under the same parent scope reuses the same scope id (and conversion
  verdicts), while distinct binder types remain strictly separate.
- `TyClo::scope_key` canonicalizes closed atomic types (`Nat`, `Unit`, `Empty`,
  `SEmpty`, `Ty`), monomorphic named types (`El(GlobalTm(Const(p), empty))`),
  and syntactic closures via `ValueArena::scope_env_id` (ignoring `OWNER` tags
  via `env.gshift()` and structurally interning only the `type_local_use(body)`
  observable prefix of `env` so re-opening a binder type with `open_ty` /
  `extend_vars` shares the same scope id instead of minting a fresh id per
  `EnvNode`).
- `Values::tm_memo_key` scopes pending-binder pairs (`sat > home`) by their
  pending binder window `env.pending_scope_id(min_home, max_sat)` (any capture
  already inside a shared `TmClo` predates sibling branch divergence because
  `ValueArena::tm_syn` keys shared syntax on the full `env.scope_id`), scopes
  arena-wide `var(l)` singletons by `env.scope_at(l + 1)`, and scopes other
  already-saturated closures by `env.base_scope_id`.

Verified on a full uncached check of `lib/std/arch/x86_64/x86_64.hthr` (all
5,127 declarations): `EXIT=0`, zero `OutOfFuel`, recovering 100% of memo hits
versus disabling `scope_id` while keeping all soundness tests passing:

- `decode_alu32_ri32_complete`: 37,012 ms (`oof=2`) -> 487 ms (`oof=0`, 76x)
- `decode_shift32_complete`: 25,511 ms (`oof=1`) -> 329 ms (`oof=0`, 78x)
- `decode_cmp_r8i_complete`: 12,796 ms (`oof=1`) -> 116 ms (`oof=0`, 110x)
- `decode_unary32_complete`: 6,751 ms (`oof=1`) -> 67 ms (`oof=0`, 100x)
- `decode_imul32_ri_complete`: 4,549 ms (`oof=1`) -> 34 ms (`oof=0`, 132x)
- `decode_byte8_rr_complete`: 2,799 ms (`oof=1`) -> 50 ms (`oof=0`, 56x)
- `erase_normal_commute`: `OutOfFuel` -> 58 ms (`oof=0`)

Also verified the other fuel regressions exposed past `semantic_x86_warmup`
all pass: `lib/native/function_ir/function_ir_lower_calls.hthr` (`wide_emits`),
`lib/_tests/std/num/creal_tests.hthr` (`half_terms`), `lib_std_creal`, and
`lib/native/crypto/sha256_schedule.hthr` (`Sha256::expand_loop::runs_held`).

Added regression tests in `crates/kernel/src/value.rs` and
`crates/kernel/tests/conv_memo_scopes.rs`, and verified
`semantic_x86_warmup::x86_semantic_prefix_is_ready` passes.
