---
title: Small-leaf inlining and automatic compositional O(N) checking/placement for owned fn
status: closed
labels: [native,ownership,optimizer,perf]
area: heather-in-heather
milestone: [nh-ownership]
created: 2026-12-09
updated: 2026-12-09
---

Porting `cc_solve` (43 routines) and `cutsat_solve` (69 routines) to `owned fn`
plus inspecting their generated assembly (`crates/linked/generated/{cc_solve,cutsat_solve}.s`)
and cold elaboration profiles surfaced two high-leverage performance wins:

1. **Small-leaf inlining (runtime speed & code size) — LANDED (`9e094e3c6`):**
   - Inlined small pure leaf `owned fn`s (`cc_rd`/`cc_wr`/`cs_rd`/`cs_wr`,
     `cs_is_neg`/`cs_abs`/`cs_sm_add_mag`, `cc_sig_hash`, etc.) at `Body` IR
     level in `lib/lang/ownership/owned.hthr` with aliasing and local-depth
     guards.
   - Measured deltas (`EndToEnd` zero-axiom certified):
     - `cc_solve`: 14,007 → 12,218 B (-12.8%), calls 225 → 80 (-64.4%),
       `[rsp+…]` spills/reloads 1,453 → 752 (-48.2%).
     - `cutsat_solve`: 19,751 → 16,908 B (-14.4%), calls 221 → 104 (-52.9%),
       `[rsp+…]` spills/reloads 1,974 → 1,015 (-48.6%).

2. **Automatic compositional $O(N)$ `::checked` / `::placed` & `::ir` sharing (compile-time):**
   - `--timings` on `cc_native.hthr` (56.5s) and `cutsat_native.hthr` (70.3s)
     showed that intermediate helpers still consume **65% (36.8s)** and
     **80% (56.2s)** of module check time.
   - **Root cause ($O(N^2)$ transitive re-work in `owned.hthr::publish_checked`):**
     For every `owned fn` $f_k$ in a call chain $f_1 \leftarrow \dots \leftarrow f_N$,
     `publish_checked` builds the full transitive `fs = [f_k, callee_1, ..., callee_m]`,
     re-quotes every callee's full `Body` AST into `$f_k$::program`, re-runs
     `prog_refusal` and `place_prog_ok` over all $k$ functions in Meta, and emits
     `q_checked_chain` / `q_placed_chain` that kernel-check `refl` on all $k$
     functions again.
   - **Fundamental fix (Option 1 — 100% automatic, zero new syntax, backwards-compatible):**
     Both `check_func` and `Func::place` are already modular per function —
     they only read the function's own body plus its callees' `Sig`s and `ds`,
     never callees' bodies:
     - Check and place each `owned fn`'s own body (+ its own local lifted loops)
       once, publishing reusable per-function self-theorems (or indexing
       already-published callee `::checked`/`::placed` proofs).
     - Prove compositional transport lemmas (`check_func_remap` and
       `place_func_remap` under `SNamed(k)` / `Call(idx)` renumbering — and
       direct zero-remap reuse when `ds` and callee `Sig`s agree, the common
       same-module case!) so `q_checked_chain` and `q_placed_chain` discharge
       spliced callees in $O(1)$ instead of re-running `refl` on their bodies.
     - Share `Global(<callee>::ir)` references inside `<name>::program` whenever
       no AST renumbering is needed instead of re-quoting the callee's full
       `Body` AST.
     - Drops multi-function `owned fn` module check complexity from $O(N^2)$ to
       $O(N)$ (projected ~65–70s → ~15–20s on `cc_native`/`cutsat_native`)
       while keeping `<name>::program`, `<name>::checked`, and `<name>::placed`
       intact on every `owned fn`.

## Related

- `lib/lang/ownership/owned.hthr` (`publish_checked`, `q_checked_chain`, `q_placed_chain`, `OwnedEntry`)
- `lib/lang/ownership/checker.hthr`
- `lib/lang/ownership/placement_body.hthr`, `lib/lang/ownership/placement_top.hthr`
- `crates/linked/benches/native/data_structures.rs` (`ds/solver/{cc,cutsat}`)
- [[bytes-level-passes]]

## Done when

- Small non-recursive leaf `owned fn`s inline cleanly with zero-axiom `EndToEnd`
  certificates and measurable code-size / `scripts/bench-native --ds solver`
  speedups on `cc_solve` and `cutsat_solve`. ✓ (`9e094e3c6`)
- `publish_checked` reuses already-published callee `::checked`/`::placed`
  proofs (and `<callee>::ir` where unremapped) compositionally in $O(1)$ per
  callee, turning multi-function `owned fn` check time from $O(N^2)$ into
  $O(N)$ with zero new syntax and zero axioms. ✓ (`1aa34d3b6`)
- Regenerated linked solvers (`cc_solve.s`, `cutsat_solve.s`) verified 115/115
  in `heather-linked` with **1.96×–2.16×** runtime speedups on `ds/solver/cc`
  and **1.23×–1.90×** runtime speedups on `ds/solver/cutsat`. ✓
