# Research-Tree & Capability Map

Last updated: **2026-12-05** (`16d381cfb`).

A living capability map complementing [`docs/roadmap.md`](roadmap.md) (which
owns area priorities and milestone definitions). Where `roadmap.md` tracks
milestones and `scripts/issue areas` tracks open counts, this file tracks
**what actually works today**, **how the major research trees pull on shared
foundations**, and **which cross-cutting nodes unlock multiple directions at
once**.

> **Maintenance rule:** Update this map whenever a major wave or milestone
> lands — promote completed frontiers into "Solid Today", trim retired
> bottlenecks, and record new cross-cutting unlocks. Keep it concise and
> grounded in files that actually exist on `master`.

---

## 0. Shared Foundations (Under Every Tree)

| Layer | Solid Today | Active Frontier / Drag |
|---|---|---|
| **Kernel, Elab & Perf** | Zero-axiom kernel (`DeLaM` + `W`/`M` inductives & codata), parallel kernel gate, semantic images, incremental `--cache`, `LazyDecl`, packed `Level`, DAG-memoized unifier/`omega`, vouched cert replay. | Moving reflection/certgen/passes out of Rust into Heather; proof modularity (`lang-proof-modularity`) so large proofs stay opaque at boundaries and don't re-elaborate internals. |
| **x86-64 & Linux Model** | `lib/std/arch/x86_64/x86_64.hthr` models **94** canonical GNU `as` forms (64-bit ALU, shifts, `MUL`/`DIV`, `BSWAP`, `SETcc`, `Endbr64`, `Lea`, `Cmov` all 16 cc, 32-bit zero-extending ops on low regs, reg `MOVZX`/`MOVSX`, `Movsxd`, jumps/calls/syscalls); `linux_x86_64_wp.hthr`, `elf64.hthr`, and coinductive interaction trees (`CoTree`/`Eutt` **all done**). | Memory-operand `MOVZX`/`MOVSX`, 32-bit `R8D–R15D`, non-canonical `8b /r` encodings, signed `IDIV`, variable shifts, SIMD/SSE, and foreign ABI edges (red zone, 16-byte stack alignment). |
| **Native IRs & Ownership** | Two zero-axiom pipelines: (A) `runtime fn` → `FunctionIR` → x86/ELF (9 GNU tools, linked `sha256_*`/`sha512_*`, linked `scan_token`/`scan_tokens` in `crates/linked/generated/`), and (B) `owned fn` → `placement` → `lib/native/bytes_level/` → x86/ELF/System V `.s` (`uf_find`/`uf_union` with closed-form `spec_closed.hthr`, `sort_u64`, `lex_toks`, `wc_c`, `memchr8`, `arith.hthr`). | Completing & unifying onto `bytes_level`: `Fresh` Stage 5 (grown-spans x86 contract + ELF bump arena), small stack arrays (`[u64; N]`/`[u8; N]`), mixed-width packed records, and verified `Refines` optimizer plans/searchers over `bytes_level`. |
| **Stdlib & Math** | Constructive `Nat`/`Int`/`BitVec` (`bitvec_bounds.hthr` named moduli/min/max), full IEEE + P3109 floats (`float-*` mostly done), `CoTree`/`Eutt`, parser library, SHA-256/512. | Settled algebra/order class hierarchy, finite maps/big-ops, Reals/analysis, and `datarepr` separation between logical and runtime layouts. |

---

## 1. Research Tree: Heather-in-Heather

*Goal: Write real systems and compiler code in Heather, prove it, compile it to
fast native code, and dogfood Heather's own compiler and optimization passes
natively.*

```text
[Language & Owned Ergonomics]   <-- solid for first-order imperative kernels
                                    (while/for, else if, +=/-=, !=, b'a', xs[i],
                                     /, %, .as_u8() casts, flat enums, match,
                                     uniform-width packed List<Tok>, closed-form linked exports)
   ├── Dynamic Memory ──────────► Fresh Stage 5 (grown-spans x86 + ELF arena) ─► Growable Vec / arena handles ─► sort, tac, parsers
   ├── Scratch & Layout ────────► Small stack arrays ([u64; N]) + mixed-width packed records + signed div / variable shift
   └── Pipeline Convergence ────► Unify runtime fn / FunctionIR onto bytes_level (one IR, one contract)
                                         │
[Compiler Quality & Dogfooding]          ▼
   ├── Verified Optimization ───► Plans replayed + rules as theorems + untrusted searchers over bytes_level
   │                              (docs/native/optimizer-design.md, issues/bytes-level-passes.md:
   │                               word rules, forwarding, dead stores, LICM / hoist packed_count DIV, better regalloc, jump tables)
   ├── Native Self-Hosting ─────► Linked lexer (scanner already linked) ─► full self-lexer ─► crates/numeral ─► Source::compile
   └── Logic Out of Rust ───────► Move reflector / planner / certgen / searchers from Rust into Heather metaprograms
```

### Status Snapshot
- **Done:** `crates/linked` links zero-axiom Heather-compiled `sha256_*`/`sha512_*`, `scan_token`/`scan_tokens`, and `owned fn` `uf_find`/`uf_union` (`OWNED.tsv`, guarded by kernel-checked `<p>_pres_total`). `Fresh` is **4/5 stages done** (surface, weakened placement invariant, bytes-level `Alloc`, `Fresh` → `Alloc` placement).
- **Next unlocks:**
  - `Fresh` Stage 5 (`issues/owned-io-fresh-buffers.md`) — runtime heap allocation in x86/ELF.
  - `bytes_level` optimizer replayer/passes (`issues/bytes-level-passes.md`, `docs/native/optimizer-design.md`) and/or small stack arrays (`issues/owned-div-rem-and-stack-arrays.md` Part 2).
  - Packed-record follow-ups (`issues/owned-packed-records-followups.md`: mixed-width records, loop-state records, hoisting `packed_count` `DIV`).

---

## 2. Research Tree: Verified Linux & Drop-in `.o` Replacement

*Goal: Replace real C `.o` modules (Linux `lib/`, `crypto/`, parsers, libc/zlib)
with clean MIT/Apache Heather cores wrapped in thin C-ABI adapters, proving
behavioral equivalence / refinement against GCC `.o`s and surfacing real
upstream bugs.* Design: [`docs/native/verified-drop-in-equivalence-design.md`](native/verified-drop-in-equivalence-design.md),
tracked in `issues/foreign-binary-contracts.md`.

```text
[Anchor A: Heather → .o]              [Anchor B: Foreign .o → Model]
  owned fn + spec + EndToEnd (D0 ✓)     ELF read + encoder-checked lift-obj (D1 ✓)
         │                                      │
         │                              x86-64 GCC ISA Pack:
         │                                ├── D2 straight-line leaves (✓ 17/18 Ubuntu GCC -O2 leaves)
         │                                ├── D2b byte scans (✓ memory MOVZX/MOVSX + CMP r8/imm8, R8D–R15D, NOPs)
         │                                ├── Next: ADC/SBB, word/RIP-relative memory operands, 64-bit ALU on memory
         │                                └── Later: SSE/AVX, Linux-kernel ABI (-mno-red-zone)
         │                                      │
         └──────────────┬───────────────────────┘
                        ▼
             [Equivalence & Bug-Finding]
               ├── Mode 1 (Spec-in-the-Middle):
               │     ├── Straight-line leaf (D3 ✓: max_u64 + buggy-C negative control)
               │     ├── Looping buffer functions (D3-loops ✓: GCC sum_bytes + p[i+1] negative control; next memchr, adler32, crc32)
               │     └── Automated counterexamples (fix bv_decide borrow_sub_bit + wire counterexample.rs)
               ├── Mode 2 (DDEC / Semantic Program Alignment, D4):
               │     └── Trace-guided cutpoint invariants + CEGAR for complex C functions without hand-written specs
               └── Verification Explorer (D5):
                     └── Green (proved drop-in) / Yellow (bug/UB diff!) / Red / Gray (missing-opcode census)
```

### Status Snapshot
- **Done:** D0 (`memchr` interposed on libc + `sort_u64` in `crates/cli/tests/native_dropin.rs`), D1 (`heather lift-obj` checked through `assemble` by `refl`), D2 (94 x86 forms including `endbr64`, `lea`, `cmovcc`, 32-bit zero-ext, reg `movzx`/`movsx`), straight-line D3 (`examples/owned-native/mode1.hthr` + `native_lift_obj.rs`), D2b (byte memory operands, `Alu32Rex`, NOPs: GCC byte-scan loops lift), D3-loops (GCC's looping `sum_bytes` meets `owned fn sum_bytes`: `x86_64_loop_runs.hthr` + `crates/cli/tests/fixtures/lift_obj/c_sum_mode1.hthr`).
- **Next unlocks:**
  - Fix `issues/bv-decide-borrow-bit-false-witness.md` + wire `crates/elab/src/counterexample.rs` into D3 so `cmp`/`jb`/`cmovae` proofs close automatically and buggy `.o`s surface concrete witnesses automatically.
  - More D3-loops (GCC's `memchr` / `adler32` / `crc32` byte loops, and a generator for the per-layout loop proof that `c_sum_mode1.hthr` writes by hand) and a concrete-run witness for a buggy loop.
  - Composing Anchor A's `EndToEnd` with Anchor B's `Site::Returns`/`Wp` into a single byte-to-byte theorem, and scaling to real Linux `lib/` & `crypto/` `.o`s.

---

## 3. Research Tree: Simple Proofs & Tactics-in-Heather

*Goal: Routine CS, systems, and math proofs close in 1–2 lines; tactics live in
Heather (extensible, untrusted, kernel-checked) and return structured search
state or concrete counterexamples when stuck.*

```text
[Host Elab Interface (✓)] ──► [Blackboard & Pluggable Micro-Solvers in Heather (✓)]
                               (lib/std/tactic/blackboard.hthr + 10 solver_*.hthr,
                                cs_grind, induct_grind with functional induction + xs[i] loops,
                                registered(T) for mono + FrameRule/GrindRule/LensRule, cases h)
                                             │
       ┌─────────────────────────────────────┼────────────────────────────────────┐
       ▼                                     ▼                                    ▼
[Engines & Registries in Heather]   [Domain & Program Automation]       [Diagnostics & Modularity]
  • Migrate core grind/simp/omega     • Fix bv_decide borrow_sub_bit      • Counterexamples on failure
    pieces cleanly to Heather         • Wp + loop-invariant tactic          (counterexample.rs + differential
  • Finish registered(T) migration      for x86 & owned fn proofs           overflow vs bound diagnostics)
    (norm_num, cast, interval, simp)  • CutSat / nonlinear arith / casts  • Structured search-state return
  • Certificates built as terms       • Remaining cases h / inner-split     (`ai-facing-tooling`)
    rather than re-elaborated source    gaps (`rule-fire-inner-scrutinee`)• Interface definitions / barriers
```

### Status Snapshot
- **Done:** `tac-in-heather`, `blackboard.hthr` + 10 micro-solvers, `cs_grind`, `induct_grind` (with functional induction and proven `xs[i]` loop reads), `omega`/`bv_omega`/`bv_decide`/`ring`/`linarith`/`simp`/`calc`, `register def` + `registered(T)` (used by `mono` and `cs_grind`), `cases h`.
- **Next unlocks:**
  - `issues/bv-decide-borrow-bit-false-witness.md` + `counterexample.rs` integration (`issues/tactics-differential-counterexample-diagnostics.md`).
  - `Wp` obligation tactic for looping x86 / foreign binaries (`issues/wp-obligation-tactic.md`).
  - Finishing registry migration (`issues/automation-lemma-registries.md`) and deciding which tactic cores move into Heather next vs stay native Rust primitives.

---

## 4. Downstream Horizons (Sitting on Top of 1–3)

- **Mathematics (`steady`):** Binary floats + P3109 are already strong (`float-values`/`rounding`/`error`/`arith`/`eft`/`reals`/`p3109` done). Main pulls: `math-classes` (settled algebra/order hierarchy), `math-finite` (big ops / `Fin`), `math-reals` (analysis), `math-number-theory` (`ZMod`, crypto fields).
- **Heather → Lean/Coq Export (`next`):** Independent trust check — export a closed `Nat`/`List` fragment and recheck externally (`export-fragment`).
- **Machine Learning (`next`, Wick) & GPU (`horizon`):** Pull from `math-float` + `math-finite` + `math-reals`, and GPU later pulls from `heather-in-heather`'s native/memory/optimizer stack.
- **Rust-in-Heather & Lean-in-Heather (`horizon`):** Pull directly from `heather-in-heather`'s ownership/memory model and `interaction-trees` (already done).

---

## 5. Current Cross-Cutting High-Leverage Nodes

Work that advances **multiple** trees simultaneously:

1. **`bv_decide` `borrow_sub_bit` fix + `counterexample.rs` in D3** — advances *Tactics*, *x86 proofs*, and *Verified Linux* (auto-proving `cmp`/`cmovcc` + automatic bug witnesses).
2. **Drop-in D2b (memory `MOVZX`/`MOVSX`, `R8D–R15D`, `8b /r`) + D3-loops (`Wp` loop contracts for GCC `-O2` `memchr`/`adler32`/`crc32`)** — advances *x86-64 model*, *Verified Linux*, and *`Wp` proof automation*.
3. **`Fresh` Stage 5 (grown-spans x86 contract + ELF bump arena)** — completes dynamic allocation in *Heather-in-Heather* (`owned-io-fresh-buffers.md`), unlocking self-allocating native tools & `Vec`/arena handles.
4. **Optimizer replayer / passes on `bytes_level` + small stack arrays** — opens the *Optimizer* branch (`docs/native/optimizer-design.md`, `issues/bytes-level-passes.md`, `issues/owned-div-rem-and-stack-arrays.md`) compounding across lexer, crypto, and drop-in `.o`s. *(Design discussion pending.)*
5. **Tactics-in-Heather & registries** — finishing `registered(T)` across remaining tactics, `Wp` automation, and moving core tactic logic into Heather cleanly. *(Design discussion pending.)*
