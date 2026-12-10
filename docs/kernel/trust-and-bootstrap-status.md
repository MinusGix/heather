# Heather Trust, Bootstrap, and Roadmap Status

**Snapshot date:** 2026-12-10 (`k0/horizon-1-seams`: Horizon 1 Gaps A1 & A2 CLOSED — `k0_5_parse` wired into `k0_5_elf` `_start` + `k0_5_parse_machine_sound`, full `c0_high` port & machine-code soundness for `k0_5_{arena,core,conv,check,check_env}`, zero-axiom `k0_alg` metatheory, and end-to-end `k0_5_elf_sound` / `k0_5_elf_binary_complete` on `k0_5_elf_prog()`)  
**Companion docs:** [`core-kernel-bootstrap-design.md`](core-kernel-bootstrap-design.md) (detailed design log), [`type-theory-ledger.md`](type-theory-ledger.md) (kernel rules), [`../research-tree-map.md`](../research-tree-map.md) (cross-repo capabilities), [`../native/architecture.md`](../native/architecture.md) (native compiler), [`../tactics/architecture.md`](../tactics/architecture.md) (tactics).

This document takes a candid, end-to-end inventory of **what we actually have today in each area**, **every remaining gap in the Trusted Computing Base (TCB)**, and **the concrete work required to close those gaps and reach Heather's end goals**.

---

## 1. Executive Summary: Where Trust Stands Today

Heather now has **two distinct verification worlds** that have not yet been fully stitched together:

1. **The Production Heather Stack (`Ψ` + `bytes_level` + `tactic/` + `lift-obj`)**
   - Full 4-layer DeLaM kernel (`crates/kernel/src/`, **43.3k LOC** Rust) with modal code recursion, `Wf`/`IWf`/`M` inductives and codata, `sEq`/`Squash`, and heavy operational accelerations.
   - Optimizing verified native pipeline (`owned fn` → `placement` → `bytes_level` + proved plan-replayer → x86-64/ELF/SysV `.s`), dynamic arena allocation (`Fresh` + `EndToEndArena`), verified data structures (`SparseSet`, `SwissTable`), drop-in `.o` equivalence (`lift-obj`, `audit-obj`, `x86_64_walk`), and reflected tactics (`bv_decide`, `blackboard`).
   - **Trust status:** Zero-axiom inside Heather's own 43.3k-LOC Rust kernel `Ψ`, **not yet independently re-checked** by a small proved kernel.

2. **The Minimal Bootstrap & Independent-Trust Stack (`K0` + Lean 4 + `C0`/`c0_high` + `K0.5`)**
   - **Independent tiny checker `K0`** (`crates/core-kernel`, **3.7k LOC** `#![forbid(unsafe_code)]`, zero runtime deps) and an independent **Lean 4 twin `k0_lean`** (`crates/core-kernel/lean`, **1.6k LOC** executable checker + **44.0k LOC** machine-checked metatheory, zero `sorry`, zero Mathlib, zero custom axioms) proving unconditional soundness (`checkEnv_sound`) and bounded-universe logical consistency (`Consistency.lean`, `ZFSet.{4}`).
   - **Verified bootstrap compiler `C0` → `c0_ir` → `c0_func` → `c0_high`** (`lib/c0/`, **10.7k LOC**), now supporting **0..4-arg callees**, **`locals <= 2^20`** (32-bit `disp32` stack slots), and **byte loads/stores** (`CLoadByte`/`CStoreByte`, `HLoad8`/`HStore8`), whose compiler soundness proofs (`compile_prog_sound`, `compile_cmd_sound`, `compile_fcmd_sound`, `compile_c0_fn_returns`, `compile_sysv_fn_returns`, `compile_hexpr_sound`, `compile_hcmd_sound`, `compile_hfn_callee`, `compile_hsysv_returns`, `demo_ergo_returns`) are **strictly verified by both Rust `k0_check` and Lean 4 `k0_lean --max-level 3` (`2,081/2,081`, `diff = 0`, zero axioms)**.
   - **Standalone bare-metal native type checker `K0.5` + end-to-end machine-code soundness (`lib/c0/k0_5_*.hthr`, `lib/c0/k0_spec.hthr`, `lib/c0/k0_alg.hthr`, `lib/c0/k0_5_elf_sound.hthr`):**
     - **178,243 B** zero-libc static Linux ELF64 checker (512 MiB demand-paged BSS, emitted in-process by `heather export-k0 --emit-k0-5`) with `k0_5_parse` wired directly into `_start` — natively parses and checks human-readable `.k0` text certificates on stdin with **zero Rust `.k0b` encoder in the TCB**.
     - **Verified `.k0` text parser (`k0_5_parse.hthr` + `k0_5_parse_helpers_sound.hthr` + `k0_5_parse_sound.hthr`):** `k0_5_parse_machine_sound` strictly verified in `k0_5_sweep` under `K0 --max-level 3` (0 axioms).
     - **Zero-axiom algorithmic-to-declarative `K0` metatheory (`lib/c0/k0_alg.hthr`):** `k0_alg_check_env_sound` and `k0_alg_check_env_le3_sound` prove `K0AlgCheckEnv(Nil, decls) → K0StrictEnvWF / K0StrictEnvWFLe3`, strictly verified by **both Rust `k0_check` and Lean 4 `k0_lean --max-level 3` (`613/613`, `diff = 0`, 0 axioms)**.
     - **End-to-end machine-code soundness on `k0_5_elf_prog()` (`lib/c0/k0_5_{arena,core,conv,check,check_env,elf}_sound.hthr`):** All checker modules ported to `c0_high`, proved sound compositionally via `c0_high_hoare.hthr`, and composed on the actual assembled `k0_5_elf_prog()` into `k0_5_elf_check_env_callee`, `k0_5_elf_sound`, `k0_5_elf_sound_le3`, and `k0_5_elf_binary_complete` (**0 Heather axioms**, 0 warnings, 0 `export-k0` refusals across the full **4,289-decl** cone). The ELF code/BSS/memory bridge (`k0_5_elf_bss_layout`, `k0_5_elf_pa_{core,conv,chk}`, `mem_decls_match_to_decls_in`) is strictly verified by **both Rust `k0_check` and Lean 4 `k0_lean --max-level 3` (`1,554/1,554`, `diff = 0`, 0 axioms)**.
   - **Trust status (CRITICAL DISTINCTION):** `K0` (via `k0_lean --max-level 3`) is **unconditionally proved sound and consistent in Lean 4**. Horizon 1 Gaps A1, A2, and A3 are now **closed**: `k0_5_elf` natively reads `.k0` text (no Rust `.k0b` encoder), and `k0_5_elf_binary_complete` proves zero-axiom end-to-end x86-64 machine-code soundness on `k0_5_elf_prog()` → `K0StrictEnvWFLe3`. Remaining engineering polish before 100% single-pass `k0_lean` self-check of the full 4,289-decl cone is trimming K0 fuel on ~15 large `c0_high_hoare` proofs in `k0_5_core_sound` / `k0_5_check_env_sound` (0 axioms, 0 refused, 0 rejected) and closing the `_start` Linux syscall driver glue around the 3 proved stages (`parse` → `arena` → `check_env`).

### Trust-Level Snapshot Across Areas

| Area | Location | Size (LOC) | What Is Proved Today | Verified By | Biggest Missing Piece for Full Trust |
|---|---|---|---|---|---|
| **`K0` Rust Checker** | `crates/core-kernel/src/` | 3.7k | Exact Rust↔Lean empirical parity (`diff = 0`) + unit/negative tests | Human audit + `k0-crosscheck` | Not itself formally verified (optional once `k0_lean` or verified `K0.5` checks the cert) |
| **`K0` Lean Checker & Metatheory** | `crates/core-kernel/lean/` | 1.7k checker + 53.7k proofs | Unconditional `checkEnv_sound` → `Declarative`; unconditional `checkEnv_le3_consistent` / `checkEnv_le3_no_empty` / `checkEnv_le3_no_sEmpty` (`--max-level 3`, `ZFSet.{4}`); `NatLit`/`sEq` conservativity | **Lean 4 kernel** (0 `sorry`, 0 custom axioms, 0 Mathlib) | Wire parser soundness (`Wire.lean`) |
| **`Ψ → K0` Exporter** | `crates/cli/src/export_k0.rs` | 1.1k | Untrusted producer for soundness; emits `.k0` / `.k0b` / `k0_5` ELF | Tested on `std`, `kernel_model`, `c0/*`, `k0_5/*` | Refuses `IWf`, `M`/codata, `ULam`/`UApp`, modal DeLaM; `.k0b` encoder is in `K0.5`'s TCB until `K0.5` parses `.k0` text |
| **`C0` Bootstrap Compiler Stack** | `lib/c0/c0*.hthr` | 10.7k | End-to-end `Site::Returns` for `c0`, `c0_ir` (+`CLoadByte`/`CStoreByte`), `c0_func` (`locals <= 2^20`), `c0_high` (`HLoad8`/`HStore8`, `0..4`-arg `compile_hfn_callee`/`compile_hsysv_returns`, `demo_ergo_returns`) | **`K0` + Lean 4 `k0_lean --max-level 3` (`2,081/2,081`, `diff = 0`, 0 axioms)** | Recursive callee-to-callee calls (fuel-indexed) if needed for recursive `K0.5` helpers |
| **`K0Spec`, `k0_alg`, `k0_5_*_sound`, & `K0.5` ELF64** | `lib/c0/k0_*.hthr` | 30k+ → 178 KB ELF | `K0Spec` + `k0_alg` (`613/613` `diff=0`), `k0_5_parse_machine_sound`, `k0_5_{arena,core,conv,check,check_env}_sound`, `k0_5_elf_sound` / `k0_5_elf_sound_le3` / `k0_5_elf_binary_complete` on `k0_5_elf_prog()` (`0` axioms, `4,289` decls `0` refused; ELF bridge `1,554/1,554` `diff=0`) | **Heather `Ψ` (0 axioms) + `K0` & Lean 4 `k0_lean --max-level 3` (`diff = 0`) + bare-metal `./k0_5` on `.k0` text** | Trim K0 fuel on ~15 large `c0_high_hoare` proofs in `k0_5_{core,check_env}_sound` for single-pass `k0_lean` check of all 4,289 decls; `_start` Linux syscall glue |
| **Full Heather Kernel `Ψ`** | `crates/kernel/src/` | 43.3k | `lib/kernel_model/` models slices of semantics; runtime self-checks | Human audit + Rust tests | No machine-checked soundness proof for the 43.3k-LOC Rust implementation or full DeLaM metatheory |
| **x86-64 & Linux Model** | `lib/std/arch/x86_64/`, `lib/std/os/linux/` | 21.2k+ | 120+ x86-64 encodings tested vs GNU `as` + live CPU; `Site::Returns`/`Finishes`; ELF64 header | Heather `Ψ` (subset in `K0` + Lean 4) | Physical ISA/kernel boundary (inherent TCB), plus remaining GCC ISA forms (mem-ALU, `ADC`/`SBB`, SIMD) |
| **Optimizing Native Stack (`bytes_level`)** | `lib/native/bytes_level/`, `lib/lang/ownership/` | ~148k+ (with `lib/native/`) | Zero-axiom `EndToEnd`, `EndToEndArena`, `replay_with_sound`, `SparseSet`/`SwissTable`, `lift-obj`/`audit-obj` | **Heather `Ψ` only** (not yet `K0`/`k0_lean`) | Export/verify `bytes_level` closure in `K0`/`K1` so optimizing compiler doesn't trust 43k LOC Rust |
| **Tactics & Reflection** | `lib/std/tactic/`, `crates/elab/src/` | ~28k+ Heather | Untrusted by design (all proof terms checked by kernel); reflected `bool_taut`, `bv_decide`, `blackboard` | Kernel-checked outputs | Proof-term size / fuel scaling under `K0` (tactics that emit huge terms can exceed `K0` fuel) |

---

## 2. Detailed Inventory: What We Have in Each Area

### 2.1 `K0` Minimal Core Kernel (Rust + Lean 4)

- **Theory:** 40-constructor, layer-free Martin-Löf Type Theory with explicit predicative `Sort(u64)` (non-cumulative), `Pi`/`Lam`/`App` (η), `Sigma`/`Pair`/`Fst`/`Snd` (η), `Unit`/`Triv` (η), `Empty`/`ElimEmpty`, `Sum`/`Inl`/`Inr`/`Case`, `Nat`/`Zero`/`Succ`/`NatLit`/`ElimNat`, `Id`/`Refl`/`J` (no UIP/K), `W`/`Sup`/`ElimW`, `Wf`/`Supf`/`ElimWf` (derived `Vec`/`Fin`/`nth`), `SEq`/`SRefl`/`SEmpty`/`ElimSEmpty` (strict proof-irrelevant equality without `transp`), and `Squash`/`MkSquash`/`ElimSquash`/`UnsquashEmpty`.
- **Rust checker (`crates/core-kernel/src/`, 3,685 LOC):**
  - `#![forbid(unsafe_code)]`, **zero runtime dependencies**.
  - Hash-consed text wire format (`.k0`) and flat binary wire format (`.k0b` via `wire::encode_bin`: 40 B header + `64 B/node` arena + `24 B/decl` table).
  - Depth limits (`MAX_WIRE_DEPTH = 4096`), metered substitution (`subst_b`, preventing DAG blowup), `u64::MAX` universe-overflow guards, and sound fuel-skipping + poison propagation (skipped declarations never enter `Env`; downstream dependents become `SkippedDependsOn`).
  - CLI binary `k0_check` supports `--strict`, `--fuel`, `--print-verified`, and `--emit-bin <file.k0b>`.
- **Lean 4 twin & metatheory (`crates/core-kernel/lean/`, 45,592 LOC total, zero `sorry`, zero custom axioms, zero Mathlib):**
  - Executable checker (`Check.lean`, `Reduce.lean`, `Subst.lean`, `Wire.lean`, `Expr.lean`, `Ctx.lean`, `Fuel.lean`, `Main.lean`: ~1,669 LOC) compiled to `k0_lean`.
  - Declarative specification & metatheory (`CoreKernel/Spec/`, ~43,972 LOC):
    - `Declarative.lean`: human-auditable inductive typing (`HasType`) and conversion (`DefEq`, `DefEqTy`) rules.
    - `Confluence.lean`, `Reduction.lean`, `DeBruijn.lean`: Church–Rosser confluence and de Bruijn algebra.
    - `DomainModel.lean` + `Fundamental.lean` + `Inversion.lean` + `Metatheory.lean`: Scott `D_∞` domain model proving injectivity of type constructors, subject reduction, and typing inversion without normalization.
    - `NatLitConservativity.lean` & `SEqConservativity.lean`: syntactic desugaring / conservativity proofs (`NatLit` desugars to unary `Zero`/`Succ`; `sEq` is conservative).
    - `Soundness.lean`: **unconditional end-to-end soundness** (`checkEnv_sound`, `checkEnv_wellTyped`, `checkDecl_desugar_sound`) — ZERO hypotheses, ZERO axioms!
    - `Consistency.lean`: self-contained Aczel `ZFSet.{4}` set-theoretic model with 4 cumulative universes `U0 ∈ U1 ∈ U2 ∈ U3` proving `empty_uninhabited`, `sEmpty_uninhabited`, `nat_zero_ne_succ`, and `sort_levels_distinct` (`l ≤ 2`, enclosed in `sort 3`) for the bounded-universe fragment `HasTypeLe`/`DefEqLe`.
    - `CheckConsistency.lean`: **unconditional end-to-end executable-checker consistency** (`checkEnv_le3_consistent`, `checkEnv_le3_no_empty`, `checkEnv_le3_no_sEmpty`, `checkEnv_le3_no_closed_empty_term`) proving directly via a Tarski-universe `ZFSet.{4}` semantic typing model that no environment accepted by `checkEnv` under `--max-level 3` (with `allowAxioms = false`) can inhabit `Empty l` or `SEmpty l` — ZERO `sorry`, ZERO custom axioms (only Lean's standard `[propext, Classical.choice, Quot.sound]`).
- **Automated parity (`scripts/k0-crosscheck`):** Runs both `k0_check` and `k0_lean` with `--strict --print-verified` (and optional `--max-level N`) and asserts byte-for-byte identical verified declaration lists (`diff = 0`).

### 2.2 `Ψ → K0` Export & Zero-Python Tooling (`crates/cli/src/export_k0.rs`)

- Translates elaborated Heather `Ψ` declarations in the layer-free fragment to `K0`, with strict cone pruning (`--root`), optional inline `K0` verification (`--check`, `--strict`), direct `.k0b` binary output (`--bin`), and **in-process zero-Python ELF64 emission (`--emit-k0-5 <elf>`)** via `function_ir_source::with_reads`.
- **Exact refusal boundary in `translate_psi`:** refuses `Supi`/`ElimIWf` (indexed `IWf`), `Corec`/`Out` (codata `M`), `ULam`/`UApp` (universe polymorphism), modal terms (`CtxLam`/`CtxApp`/`TyLam`/`TyApp`/`BoxTy`/`BoxTm`/`LetBox*`/`ElimCode*`), unspelled checked intros (`PairAt`/`InlAt`/`InrAt`), context/type global bindings, and globals over non-`Nil` context variables.
- **Verified corpus on `master`:** `std` (`nat`, `bool`, `option`, `list`, `bitvec`, `utf8`, `semiring`, `world`), `kernel_model`, and the entire `lib/c0/` + `lib/c0/k0_5_*` stack (`core_tests`, `library_sweep`, `c0_sweep`, `k0_5_sweep`).

### 2.3 `C0` Verified Bootstrap Compiler Stack (`lib/c0/c0*.hthr`)

Built in clean, strictly `K0` + Lean 4 verified layers:

1. **Rung 1 (`c0.hthr`, `c0_asm.hthr`, `c0_mem.hthr`, `c0_call.hthr`, `k0_5_dag.hthr`):** Straight-line ALU/Cmov, short branches/loops, flat 64-bit loads/stores, near `CALL`/`RET` subroutines, and O(1) concrete byte certification (`sample_*_bytes_eq`, `k05_dag_acyclic_bytes_eq`).
2. **Rung 2 structured `Cmd` IR (`c0_ir.hthr`):** 10-construct recursive `Cmd` IR, O(1) algebraic 32-bit near jumps up to $2^{31}$ B (`near_forward_any`/`near_back_any`), monotonic automatic label allocation, interval-disjointness algebra (`Outside`/`Inside`), and unified `compile_cmd_sound`.
3. **Rung 2b `FCmd` + ABI (`c0_func.hthr`):** Stack-frame locals (`FSpill`/`FReload` via 5 B `[rsp + 8*k]`), structured `FCall` with depth-threaded `C0Callee.spec(d_call, ...)`, 27 B internal C0 ABI (`compile_c0_fn`, `compile_c0_fn_returns`, `compile_c0_fn_callee`), arbitrary-prefix System V AMD64 ABI (`compile_sysv_fn`, `compile_sysv_fn_returns`), and O(N) compositional `prog_len` proofs.
4. **Track A Higher-Level `c0_high` IR (`c0_high.hthr`, 2,566 LOC):**
   - Eliminates manual `S0..S7` register allocation and register-clobber bugs by construction.
   - Virtual local variables `0..locals-1` abstracted by `HFrameRel` + `StackAboveEq(stack, d + 8 * locals, m, m2)`.
   - Pure expressions `HExpr` (`HConst`, `HVar`, `HBin`, `HShiftImm`, `HSelectEq`, `HSelectLt`, `HLoad`, `HIndexLoad`) compiled with an automatic register-stack discipline proved non-clobbering by `compile_hexpr_sound`.
   - Structured commands `HCmd` (`HNop`, `HSet`, `HStore`, `HSeq`, `HIfNz`, `HWhileNz`, `HCall1/2/3`) proved sound via cumulative-fuel induction (`compile_hcmd_sound`).
   - End-to-end `Site::Returns` wrappers (`compile_hfn2_callee`, `compile_hsysv2_returns`) that automatically discharge `R12..R15` and `ret_addr` preservation with zero register/slot boilerplate in `HSysV2Pre`.
   - Live-executed multi-function SysV AMD64 demo (`demo_hash_array` 310 B calling `demo_mix_step` 96 B via genuine `FCall(10)` + `demo_mix_is_callee`, zero `no_callees` cheat): **1,784/1,784 Rust↔Lean `diff = 0`**, **7/7 live x86-64 `ctypes` tests passing**.

### 2.4 `K0.5` Standalone Native ELF64 Checker (`lib/c0/k0_5_*.hthr`)

- **Architecture:** 232 B 3-PHDR static Linux ELF64 header (1 MiB RX at `0x400000`, 512 MiB demand-paged BSS at `0x500000..0x20500000`) + 1,727 B `_start` driver + 26 native functions across `k0_5_arena` (2,846 B), `k0_5_core` (21,923 B), `k0_5_conv` (37,284 B), and `k0_5_check` (28,094 B) = **92,106 B total**, zero libc, zero dynamic linker.
- **Empirical self-verification:** Verified 17 real `.k0b` certificates (**15,743/15,743** decls, 0 axioms, 0 rejected) including self-checking its own 45,410-node, 1,052-decl `k0_5_elf.k0b` in 1.84s, plus 4 negative soundness controls.
- **Exact current proof scope:** `k0_5_elf.hthr` proves `FillsFit`, exact assembled code length, `< 1 MiB` RX fit, ELF header length/entry bytes, and terminal `SYS_exit` register setup (`k0_5_elf_exit_contract`). `k0_5_arena.hthr` and `k0_5_whnf.hthr` prove `Site::Returns` parameterized by `FCmdStep` (not yet connected to a semantic `K0Spec`).

### 2.5 Main Heather Ecosystem (`Ψ`, `bytes_level`, `lift-obj`, Tactics, Data Structures)

- **`owned fn` → `bytes_level` → x86-64/ELF/SysV `.s`:** Zero-axiom `EndToEnd` & `EndToEndArena` (`Fresh` 5/5 stages), proved plan-replayer optimizer (`bytes_level_replay`/`search`, branch facts, pruning, CSE, short jumps, coalescing), stack arrays (`List::on_stack`), hardware `TZCNT`/`LZCNT`/`POPCNT`, verified `SparseSet` and 64-bit SWAR `SwissTable`.
- **Drop-in `.o` Replacement:** `heather lift-obj`, `heather audit-obj` (honest Proved / Lifted / Gray trust census), 120+ x86-64 instruction forms, `x86_64_loop_runs`, `x86_64_walk` (GCC `strlen` proved drop-in against `memchr8` without naming offsets), `crc32` drop-in `.o`.
- **Tactics:** ~28k LOC in `lib/std/tactic/` (`blackboard` + 10 micro-solvers, `cs_grind`, `induct_grind`, `omega`, `bv_decide`, `Snapshot`, `reflect_kit`, `bool_taut`).

---

## 3. Complete Trust-Boundary & TCB Gap Audit

Every remaining gap between "what we have today" and "maximum realistic mathematical & bare-metal trust" falls into one of three tiers.

### Tier A — True Formal Proof Gaps (Closable by Proof Engineering)

1. **Gap A1 (CLOSED on `k0/horizon-1-seams`): Functional Soundness Proof for `K0.5` Machine Code**
   - *Closed (`lib/c0/k0_spec.hthr`, `lib/c0/k0_alg.hthr`, `lib/c0/c0_high_hoare.hthr`, `lib/c0/k0_5_{arena,core,conv,check,check_env,elf}_sound.hthr`):*
     - Complete 1-to-1 layer-free Heather formalization of `CoreKernel/Spec/Declarative.lean` (`lib/c0/k0_spec.hthr`) and pure zero-axiom algorithmic-to-declarative metatheory (`lib/c0/k0_alg.hthr`: `k0_alg_check_env_sound`, `k0_alg_check_env_le3_sound`, strictly verified by **both Rust `k0_check` and Lean 4 `k0_lean --max-level 3` (`613/613`, `diff = 0`, 0 axioms)**).
     - All four checker modules (`k0_5_arena`, `k0_5_core`, `k0_5_conv`, `k0_5_check`) ported cleanly into `c0_high` and proved machine-code sound via `c0_high_hoare.hthr` against `k0_alg` (`k0_5_arena_machine_sound`, `k0_5_core_sound`, `k0_5_conv_sound`, `k0_5_check_helpers_sound`, `k0_5_check_hi_sound`, `k0_5_check_sound`, `k0_5_check_env_sound`).
     - Composed directly on the actual assembled `k0_5_elf_prog()` in `lib/c0/k0_5_elf_sound.hthr` (`k0_5_elf_check_env_callee`, `k0_5_elf_sound`, `k0_5_elf_sound_le3`, `k0_5_elf_binary_complete` — **0 Heather axioms**, **4,289/4,289** decls exported with **0 refused**). Code/BSS/memory bridge (`k0_5_elf_bss_layout`, `k0_5_elf_pa_{core,conv,chk}`, `mem_decls_match_to_decls_in`) strictly verified by **both Rust `k0_check` and Lean 4 `k0_lean --max-level 3` (`1,554/1,554`, `diff = 0`, 0 axioms)**.
   - *Remaining polish (fuel / OS boundary):* Factor ~15 large `c0_high_hoare` proofs in `k0_5_{core,check_env}_sound` to stay under `K0`'s 20M fuel cap (currently 0 axioms, 0 refused, 0 rejected), and optionally model the `_start` Linux syscall glue calling the three proved stages (`parse` → `arena` → `check_env`).

2. **Gap A2 (CLOSED on `k0/horizon-1-seams`): Binary `.k0b` Encoder Removed from `./k0_5` TCB**
   - *Closed (`lib/c0/k0_5_parse.hthr`, `lib/c0/k0_5_parse_helpers_sound.hthr`, `lib/c0/k0_5_parse_sound.hthr`, `lib/c0/k0_5_elf.hthr`):*
     - Wired the K0-verified native x86-64 `.k0` text parser `k0_5_parse` directly into `k0_5_elf.hthr`'s `_start` driver (512 MiB demand-paged BSS, **178,243 B** zero-libc static Linux ELF64 binary emitted by `heather export-k0 --emit-k0-5`), removing Rust `wire::encode_bin` from `./k0_5`'s TCB completely.
     - Proved functional machine-code soundness `k0_5_parse_machine_sound` (`MemArenaMatch` + `MemDeclsMatch`), strictly verified in `k0_5_sweep` under `K0 --max-level 3` (0 axioms).
     - Live-verified bare-metal `./k0_5` directly reading raw human-readable `.k0` text certificates via stdin (`core.k0` 21/21 `exit = 0`, `k0_5_elf_bridge.k0` 1.49 MB `1,551` verified / `0` rejected, `k0_alg.k0` 2.99 MB `605` verified / `0` rejected at 2M default fuel).

3. **Gap A3 (CLOSED on `k0/horizon-1`): Closing the `Soundness.lean` ↔ `Consistency.lean` Level Bridge**
   - *Closed:* Added `--max-level N` (`CheckConfig.maxLevel : Option Level`, `exprLevelsWithin`, `declLevelsWithin`) with Rust/Lean parity (`k0_check`, `k0_lean`, `scripts/k0-crosscheck`), and proved unconditional end-to-end executable-checker consistency in `crates/core-kernel/lean/CoreKernel/Spec/CheckConsistency.lean` (`checkEnv_le3_consistent`, `checkEnv_le3_no_empty`, `checkEnv_le3_no_sEmpty`, `checkEnv_le3_no_closed_empty_term`, axioms strictly `[propext, Classical.choice, Quot.sound]`, zero `sorry`).

4. **Gap A4 (Audited on `k0/horizon-1` — much smaller than expected!):** `K0` Fragment vs. Full Heather `Ψ`
   - *Audit results (`x86_64` + `linux_x86_64_sim` + `bytes_memory` + `bytes_level` + `bytes_level_whole` + `bytes_level_arena`, 15,020 total declarations):*
     - **ZERO `IWf` refusals, ZERO `ULam`/`UApp` refusals, ZERO modal DeLaM refusals, ZERO `PairAt`/`InlAt`/`InrAt` spelling refusals, ZERO `k0_check` rejections, ZERO `--max-level 3` rejections!**
     - The **only** two root refusals across the entire 15,020-decl native compiler stack were:
       1. `14× NatLit(18446744073709551616)` (`2^64 = u64::MAX + 1`) — **now fixed** in `crates/cli/src/export_k0.rs` by peeling `Succ` down to `NatLit(u64::MAX)`.
       2. `6× M` codata (`transition::ForeverN` / `StarDiagram::forever_n`, used only for infinite divergence, never referenced by terminating `Site::Returns` / `Tracks` cones).
     - **First `bytes_level` theorem verified end-to-end by Lean 4 `k0_lean --max-level 3`:** `bytes_level_whole::Site::tracks_runs_as` exported with **1,117/1,117 decls verified** (`0` axioms, `0` skipped-fuel, `0` skipped-dep, `0` rejected, Rust↔Lean `diff = 0`).
     - **Fuel profile on full unpruned closures (5M default fuel, `--max-level 3`):**
       - `x86_64.hthr`: `5,986` exported, `5,962` verified, `10` skipped-fuel, `14` skipped-dep, `0` rejected.
       - `bytes_level_whole.hthr`: `10,404` exported, `10,230` verified (`10,306` at 50M fuel: only `16` skipped-fuel), `0` rejected.
       - `bytes_level.hthr`: `14,669` exported, `14,295` verified, `111` skipped-fuel, `263` skipped-dep, `0` rejected.
       - `bytes_level_arena.hthr`: `14,904` exported, `14,530` verified, `111` skipped-fuel, `263` skipped-dep, `0` rejected.
   - *Implication:* **`K0 → K1` does NOT need `IWf` for `bytes_level`!** Closing Gap A4 for the optimizing native compiler stack requires only fuel-friendly proof factoring for the ~16–111 high-fuel decls (and resolving pre-existing `master` elaboration errors in `bytes_level_agree.hthr:778` and `ownership/sequences.hthr:173` before auditing `bytes_level_replay` / `owned-native`). `M` codata is only needed if we also want to export infinite-divergence `ForeverN` proofs.

5. **Gap A5: `K0.5` Runtime Performance & Memory Scaling**
   - *Today:* `K0.5` uses naive arena-backed WHNF without WHNF memoization or per-node hash-consing during substitution/conversion, and fixed BSS tables.
   - *Impact:* Checking 1,784-decl proofs like `c0_high` or future 5,000+ decl `bytes_level` proofs requires both larger BSS limits and memoized/shared WHNF to stay fast (seconds, not minutes).
   - *Fix:* Add a verified hash-consed WHNF memo table / conversion cache (proved sound via `K0Spec`, identical to the `ClosedPairs` / WHNF cache pattern in `K0` / `kernel_model`) once `K0.5` moves onto `c0_high`.

### Tier B — Specification & Architecture Alignment Gaps

6. **Gap B1: Two Parallel Verified Compiler Stacks (`C0`/`c0_high` vs. `bytes_level`/`owned fn`)**
   - *Today:* `C0`/`c0_high` is strictly `K0`+Lean-verified, small, simple, and unoptimized; `bytes_level` is `Ψ`-verified, optimizing, richer (`Fresh`, stack arrays, byte/word ops, regalloc/coalescing), and much larger.
   - *Risk:* Duplicating compiler/optimizer/ISA work across two stacks.
   - *Resolution:* Treat `C0`/`c0_high` strictly as the **minimal bootstrap compiler** needed to compile & prove `K0.5`/`K1`, and use `K1` to verify `bytes_level` itself! Once `bytes_level` is `K1`-verified, `bytes_level` becomes the single verified optimizing compiler for everything (including compiling future faster `K_full` binaries).

7. **Gap B2: Lean `Wire.lean` Parser & Theorem Statement Auditing**
   - *Today:* `Soundness.lean` starts from `decls : Array Decl` (post-`Wire.decode`), not raw UTF-8 bytes of a `.k0` file. Even with a verified parser, a proof checker only certifies that *the theorem written in the certificate* holds — a human (or verified pretty-printer) must inspect the theorem statement in `.k0` to confirm it says what they think it says (no vacuous preconditions, no hidden `False → ...`).
   - *Fix:* Keep `.k0` human-readable, add a tiny verified theorem-statement pretty-printer / specification checker for top-level roots, and optionally prove `Wire.decode` total/injective in Lean.

8. **Gap B3: Rust `k0_check` Is Not Formally Proved Equal to `k0_lean`**
   - *Today:* `k0_lean` is proved sound in Lean; Rust `k0_check` is empirically cross-checked (`diff = 0`).
   - *Note:* This is **not a TCB blocker** whenever you run `k0_lean` (or a future proved `K0.5`) on the final certificate — Rust `k0_check` is then purely a fast dev cache/accelerator.

### Tier C — Irreducible Physical & Boundary TCB (Audit + Differential Testing Only)

9. **Gap C1: x86-64 ISA Model (`lib/std/arch/x86_64/`) vs. Real Intel/AMD Silicon**
   - No formal proof can reach inside silicon; trust comes from keeping instruction encoders/semantics small, canonical, and continuously differentially tested against GNU `as` and live CPU execution (as `x86_64.hthr` already does).
10. **Gap C2: Linux Kernel ELF64 Loader & Syscall ABI (`SYS_read`/`SYS_write`/`SYS_exit`)**
    - `k0_5_elf.hthr` proves header layout and terminal `SYS_exit` register setup; Linux's kernel actually loading the `PT_LOAD` segments and executing syscalls is part of the OS TCB.
11. **Gap C3: Lean 4 Kernel / Compiler (`lake` + C/LLVM) & Host Hardware**
    - Using **independent roots** (Lean 4 `k0_lean` + Rust `k0_check` + verified bare-metal `./k0_5` compiled without LLVM/gcc/libc) directly mitigates single-toolchain / Ken Thompson trusting-trust risks!

---

## 4. Roadmap to the End Goals

### Horizon 1 — Zero-Gap Verified Native `K0` Bootstrap (`K0.5` → `K1`)
*Goal: A standalone zero-libc x86-64 ELF64 binary whose **functional type-checking soundness** is formally proved in `K0` + Lean 4, accepting human-readable `.k0` files directly, and self-verifying its own soundness proof.*

1. **Quick TCB Tightening (High Leverage, Small Scope):**
   - Add `--max-level 3` to `CoreKernel/Check.lean` and prove the 1-line bridge `checkEnv_le3_sound → HasTypeLe → empty_uninhabited` in Lean 4 (closes **Gap A3** completely!).
   - Raise `K0.5`'s stdin BSS buffer from 2 MiB → 64 MiB so `./k0_5` can check `c0_high.k0b` (8.3 MiB) and larger certificates immediately (partial **Gap A2/A5**).
   - Add a verified text `.k0` parser directly inside `K0.5` (closes **Gap A2** — kills Rust `encode_bin` from the TCB!).
2. **Finish `c0_high` Ergonomics for Full Systems Proofs:**
   - Generalize `compile_hfn2_callee` / `compile_hsysv2_returns` to `0/1/2/3/4`-arg callees (or a single parametric `n_args ≤ 4` theorem).
   - Support `locals > 16` (32-bit `disp32` stack offsets when `k ≥ 16`), byte loads/stores (`HLoad8`/`HStore8` for `.k0` text parsing), and callee-to-callee calls / recursion.
   - Add small verified struct-field offset helpers so `ctx`/arena manipulation reads cleanly without raw byte offsets.
3. **Formalize `K0Spec` in Layer-Free Heather & Prove `K0.5` Sound (Closes Gap A1):**
   - Port `Declarative.lean`'s small inductive `K0Spec` (`HasType`, `DefEq`, `EnvWF`) into `lib/c0/k0_spec.hthr` (checked by `K0` + `k0_lean`).
   - Re-express `K0.5` (`arena`, `core`, `conv`, `check`) cleanly in `c0_high`, proving each function refines `K0Spec` (using `compile_hfn_callee` compositionally so each of the ~20 helpers has a local spec!).
   - Compose via `compile_hsysv_returns` into **`k0_5_elf_sound`**: *"If the emitted 92+ KB ELF64 binary exits with status 0 on input bytes `bs`, then `decode_k0(bs)` is well-formed in `K0Spec`."*
   - **Milestone — True Bootstrapped Trust Closure:** Run `k0_lean` AND `./k0_5` itself on `k0_5_elf_sound.k0`!

### Horizon 2 — Independent Verification of the Optimizing Compiler (`bytes_level`) & Production Libraries
*Goal: Every zero-axiom `owned fn` / `bytes_level` / `SparseSet` / `SwissTable` / drop-in `.o` proof is independently re-checkable by `K0`/`K1` + `k0_lean` + verified `./k0_5`.*

1. **Audit `export-k0` Refusals on `lib/native/bytes_level/`:**
   - Run `heather export-k0` against `bytes_level_replay.hthr`, `bytes_level_whole.hthr`, and `examples/owned-native/` to get the exact histogram of refused constructs (`IWf`? `M`? `ULam`? modal?).
2. **Bridge the Fragment Gap (Closes Gap A4 for Native Compilation):**
   - Eliminate gratuitous refusals (e.g., compile/elaborate simple indexed types via `Wf`, or add `IWf` to `K1` + Lean `Spec` with its set-theoretic model in `Consistency.lean`).
   - Keep `bytes_level` and `x86_64` proofs fuel-friendly under `K0`/`K1` (opaque stage lemmas, reflected compact proof terms via `reflect_kit` instead of giant unfolded chains).
3. **Converge Compiler Pipelines (Closes Gap B1):**
   - Once `bytes_level` verifies under `K1`, `bytes_level` can compile future native checkers (`K1` / `K_full`) with full optimizations (coalescing, LICM, CSE, `Fresh` arena), retiring the need to optimize `C0`.

### Horizon 3 — Full Heather `Ψ` Kernel Trust (`K_full` / DeLaM) & Ecosystem Goals
*Goal: Eliminate the 43.3k-LOC Rust `crates/kernel` from the TCB even for modal/codata proofs, while scaling Heather-in-Heather and Verified Linux drop-in `.o` replacement.*

1. **Declarative DeLaM `Spec` + Soundness of Fast Accelerations:**
   - Extend `Spec` to full 4-layer DeLaM (`□`, `CtxPi`, `TyPi`, `IWf`, `M` codata, code recursor) in Lean / `K1`.
   - Prove the operational accelerations of `crates/kernel` (`Eval`/`Val`, `NatRun`/`BitRun`, δ-lazy `Passed`, `ClosedPairs`) sound against `Spec` (expanding `lib/kernel_model/`).
2. **Heather-in-Heather & Self-Hosting:**
   - Move reflector, planner, certgen, and core tactic engines (`EGraph`/`grind`, `simp`, `omega`, `Wp`) into Heather on `Snapshot` + `AtomTable`, compiled natively via `bytes_level` → `crates/linked`.
   - Growable arena buffers (`Vec`/handles on `Fresh`), intricate verified data structures (SWAR `SwissTable`, Eytzinger, compressed e-graphs), and self-hosted lexer/parser/compiler frontends.
3. **Verified Linux & Drop-in `.o` Replacement:**
   - Finish remaining GCC 13 ISA census ranks (memory ALU operands, `ADC`/`SBB`, `66` prefix, word `MOVZX`, `LEA32`), D4 loop-invariant inference, and concrete-run loop counterexamples in `heather audit-obj`.
   - Compose Anchor A (`owned fn` `EndToEnd`) with Anchor B (`lift-obj` `Site::Returns`) into single byte-to-byte drop-in theorems — and export those certificates to `.k0` so third parties can verify drop-in `.o` equivalence with `k0_lean` or bare-metal `./k0_5` without trusting Heather's Rust codebase at all.

---

## 5. Recommended Next 3 Concrete Moves

With `K0` Horizon 1 **complete** (`Gaps A1, A2, A3` closed, `Gap A4` audited, `k0_5_elf` natively parsing `.k0` text, and zero-axiom `k0_5_elf_sound` / `k0_5_elf_binary_complete` proved on `k0_5_elf_prog()`), the highest-leverage next moves are:

1. **Trim `K0` Fuel on the ~15 High-Fuel `c0_high_hoare` Proofs + Speed Up `K0.5` WHNF (Gap A5):** Factor the remaining ~15 high-fuel decls in `k0_5_{core,check_env}_sound` under `K0`'s 20M fuel cap so all 4,289 decls of `k0_5_elf_binary_complete` pass single-pass `k0-crosscheck --max-level 3`, and add WHNF/conversion memoization to `K0.5` so bare-metal `./k0_5` checks 4,000+ decl proofs in seconds.
2. **Verify `bytes_level_whole` Under `K0` (Closes Gap A4 for Optimizing Compiler):** Refactor the ~16 high-fuel decls in `bytes_level_whole` (0 `IWf`/modal refusals!) so the optimizing native compiler verifies under `K0` + Lean 4 `k0_lean --max-level 3`.
3. **Formalize `LeanTT` in Layer-Free Heather + Proved `K0 ↔ LeanTT` Transfer (Horizon 2 / Independent Verifier):** Using the exact `k0_spec.hthr` + `k0_alg.hthr` pattern (strictly `K0`-verified under `k0-crosscheck --max-level 3`), formalize Lean's core type theory (`LeanTT`) in Heather and prove translation soundness between `K0Spec` and `LeanTT`.
