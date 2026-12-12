# Research-Tree & Capability Map

Last updated: **2026-12-12** (K0 Horizon 1 Gaps A1 & A2 closed on `master` — `k0_5_parse` wired into `k0_5_elf` `_start` + `k0_5_parse_machine_sound`, `k0_5_{arena,core,conv,check,check_env}` ported to `c0_high` and proved machine-code sound, `k0_alg` metatheory `613/613` `diff = 0`, and zero-axiom end-to-end `k0_5_elf_sound` / `k0_5_elf_binary_complete` on `k0_5_elf_prog()`; plus HGrind Phases 1–3a native CutSat/CC solvers, `∥P∥` Squash ergonomics, and `auto_induct` v2).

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
| **Kernel, Trust & Perf** | Full zero-axiom kernel `Ψ` (`DeLaM` + `W`/`M` inductives & codata, 43.3k LOC), parallel kernel gate, semantic images, incremental `--cache`, `LazyDecl`, packed `Level`, DAG-memoized unifier/`omega`, vouched cert replay; **independent core kernel `K0`** (`crates/core-kernel` 3.7k LOC `#![forbid(unsafe_code)]`, zero deps) + **Lean 4 twin `k0_lean`** (unconditional `checkEnv_sound` + unconditional `--max-level 3` executable-checker consistency in `CheckConsistency.lean`, `ZFSet.{4}`, 0 `sorry`/custom axioms/Mathlib) + `heather export-k0` + `scripts/k0-crosscheck --max-level 3` (`diff = 0`); **`bytes_level` audited under `export-k0`** (15,020 decls, 0 `IWf`/modal refusals, `tracks_runs_as` `1,117/1,117` `diff = 0`); **verified bootstrap compiler `C0`/`c0_high` + `c0_high_hoare`** (`lib/c0/`: `locals <= 2^20`, `HLoad8`/`HStore8`, `0..4`-arg `compile_hfn_callee`/`compile_hsysv_returns`, `2,081/2,081` `diff = 0`); **standalone 178 KB zero-libc Linux ELF64 `K0.5`** (`k0_5_elf.hthr`, 512 MiB BSS, `--emit-k0-5`, `k0_5_parse` wired directly into `_start` — natively parses & checks raw `.k0` text on stdin with zero Rust binary encoder in TCB), **zero-axiom `k0_alg` metatheory** (`613/613` `diff = 0` in Rust + Lean 4 `--max-level 3`), and **zero-axiom end-to-end machine-code soundness `k0_5_elf_sound` / `k0_5_elf_sound_le3` / `k0_5_elf_binary_complete`** directly on `k0_5_elf_prog()` (`k0_5_{parse,arena,core,conv,check,check_env,elf}_sound.hthr`, `4,289/4,289` decls exported with `0` refused; ELF code/BSS/memory bridge `1,554/1,554` `diff = 0` in Rust + Lean 4 `--max-level 3`). See [`docs/kernel/trust-and-bootstrap-status.md`](kernel/trust-and-bootstrap-status.md). | Trim K0 fuel on ~15 large `c0_high_hoare` proofs in `k0_5_{core,check_env}_sound` for single-pass `k0_lean` check of all 4,289 decls & add WHNF memoization to `K0.5`; refactor ~16 high-fuel decls in `bytes_level_whole` for full optimizing-compiler `K0` verification; formalize `LeanTT` in Heather + proved `K0 ↔ LeanTT` transfer; moving reflection/certgen/passes out of Rust into Heather; proof modularity (`lang-proof-modularity`). |
| **x86-64 & Linux Model** | `lib/std/arch/x86_64/x86_64.hthr` + `x86_64_memory_operand.hthr` model **120+** canonical GNU `as` forms (64-bit ALU, shifts, `MUL`/`DIV`, `BSWAP`, `SETcc`, `Endbr64`, `Lea`, `Cmov` all 16 cc, `TZCNT`/`LZCNT`/`POPCNT`, 32-bit zero-extending ops on all 16 regs via `Alu32Low`/`Alu32Rex`, reg & byte-mem `MOVZX`/`MOVSX`, byte-mem `CMP`, `Movsxd`, 1–11 B `Nop`s, jumps/calls/syscalls); `x86_64_loop_runs.hthr` (`Site::Finishes`), `linux_x86_64_wp.hthr`, `elf64.hthr`, and coinductive `CoTree`/`Eutt` (**all done**). | Word-mem `MOVZX`/`MOVSX`/`MOVSXD`, `ADC`/`SBB`, RIP-relative & 64-bit mem ALU, signed `IDIV`, variable shifts, SIMD/SSE, and foreign ABI edges (red zone, 16-byte stack alignment). |
| **Native IRs & Ownership** | Two zero-axiom pipelines exist today: (A) `runtime fn` → `FunctionIR` (plan-replayer optimizer `function_ir_replay.hthr`, 9 GNU tools, linked `sha256_*`/`sha512_*`, linked `scan_token*`), and (B) `owned fn` → `placement` → `lib/native/bytes_level/` → x86/ELF/System V `.s` (`uf_find`/`uf_union`, `cc_solve`, `cutsat_solve`, `sort_u64`, `lex_toks`, `wc_c`, `memchr8`, `arith.hthr`, `mode1_loop.hthr`, stack-array `crc32`). `bytes_level` has its own proved plan-replayer (`bytes_level_replay.hthr` + `bytes_level_search.hthr`, `search_accepted`, wired into `compile-owned` by default: fold + imm32 fold guard, narrow forwarding, dead reloads, merged leaves, branch facts, dead-branch pruning, CSE modulo known constants & copies, spilling coalescing), cross-decl `OwnedEntry` callee reuse, automatic compositional $O(N)$ `::checked`/`::placed` + depth-1 `::ir` sharing (`owned_modular.hthr`) + dead `LoopState` schema trimming + loop-outer `skip_branch_equations` fix (cold `cc_native` **22.0s / 60.9 MiB arena / 0 OOF**, `cutsat_native` **61.4s / 76.9 MiB arena / 0 OOF**), small-leaf `Body`-IR inlining (2× native solver speedup, -48% stack spills), `KOr`/`KAnd` + O(1) `exit_rest` dedup, counted `u64` numeral ranges (`for _ in 0..64`), 1-line `generate prove_spec_total` (`spec_auto.hthr`), `ds/solver/{cc,cutsat}` native microbenches, and `Fresh` Stage 5 (`EndToEndArena`). | LICM (facts into loop bodies), lifting the 8-word `parameter_registers()` cap (`issues/bytes-level-parameter-abi-cap.md`, deferred), finishing `translated_runs_as_old` to retire `FunctionIR`'s separate lowering, cleaning up `bytes_level`'s multi-width `Valuation()` wart (`issues/bytes-level-single-width-locals.md`), and stack arrays in callees/recursion. |
| **Stdlib & Math** | Constructive `Nat`/`Int`/`BitVec` (`bitvec_bounds.hthr` named moduli/min/max and `fits(w)`), full IEEE + P3109 floats (`float-*` mostly done), `CoTree`/`Eutt`, `When` proof-gated values (`when.hthr` with `when_val_rules` + `Option` interop), plain-`extends` collection API hierarchy (`collection_api.hthr`: `Member`/`HasKey`/`Emptiness`/`Clear`/`Lookup`/`Map`/`SeqRead`/`QueuePop`/`HandleAlloc`/`OrderedSeq`/`MinQueue` + co-located baselines `List`/`NatMap`/`AssocMap`/`BoundedList`/`RingBuffer`/`SlotMap`/`BitSet`/`SortedVec`/`MinHeap` + `SparseSet` + 64-bit SWAR `SwissTable`), parser library, SHA-256/512. | Settled algebra/order class hierarchy, finite maps/big-ops, Reals/analysis, and `datarepr` retirement onto word representations (`word_repr.hthr`: `WordRepr`/`PackedRepr`, niche `Option`, `SInt` registered; Stage 2 landed: `owned fn` holds a registered type as its word (`SInt(64)`, bit-packed records, certified x86-64) and `runtime fn` reads the registry instead of `Request::Repr`; Stage 3 deletes `datarepr`, `docs/native/storage-representation-design.md`). |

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
   ├── Dynamic Memory ──────────► Fresh Stage 5 ✓ (arena x86 + ELF arena, `--arena`) ─► arena EndToEnd ✓ ─► Growable Vec / arena handles ─► sort, tac, parsers
   ├── Scratch & Layout ────────► Small stack arrays ✓ (List::on_stack, crc32) + mixed-width packed records + signed div / variable shift
   └── Pipeline Convergence ────► Unify runtime fn / FunctionIR onto bytes_level (one IR, one contract)
                                         │
[Compiler Quality & Dogfooding]          ▼
   ├── Verified Optimization ───► Plans replayed + rules as theorems + proved baseline & untrusted searchers over bytes_level
   │                              (bytes_level_replay/search wired into compile-owned, branch facts + pruning + CSE, short jumps + coalescing; next: LICM, jump threading)
   ├── Intricate Verified DS ───► High-perf / cache-friendly / bit-parallel data structures & algorithms (unlocked by Fresh + optimizer:
   │                              flat SwissTable/Robin-Hood, Eytzinger/van Emde Boas, succinct/arena structures, compressed e-graphs)
   ├── Native Self-Hosting ─────► Linked lexer (scanner already linked) ─► full self-lexer ─► crates/numeral ─► Source::compile
   └── Logic Out of Rust ───────► Move reflector / planner / certgen / searchers from Rust into Heather metaprograms
```

### Status Snapshot
- **Done:** `crates/linked` links zero-axiom Heather-compiled `sha256_*`/`sha512_*`, `scan_token`/`scan_tokens`, and four `owned fn`s in `OWNED.tsv` with closed-form `SpecTotal` (`# precondition: closed`) and 100% safe `&mut [u64]` wrappers: `uf_find`/`uf_union`, **`cc_solve`** (`lib/native/solver/cc_native.hthr`, 43 routines, 13.9 KB certified x86-64 — 2.27× smaller than `runtime fn`), and **`cutsat_solve`** (`lib/native/solver/cutsat_native.hthr`, 69 routines, 20.0 KB certified x86-64 — 2.53× smaller than `runtime fn`). Generic reflected `SpecTotal` automation (`lib/lang/ownership/spec_auto.hthr`, `auto_spec_total`) and full linear certificate staging for large multi-function `compile-owned` programs (`bytes_level_staged.hthr`, `owned_optimized.hthr`, `crates/cli/src/owned/staged.rs`) landed alongside them. `Fresh` is **5/5 stages done**: an allocating `owned fn` lowers at an arena (`Program::lower_arena`: the `Alloc` leaf's checked bump, the arena's exhaustion one spent stop with the stack's), is stated whole from the start code (`lower_started_arena_runs`, `StartRunsDone`), and `compile-owned --arena` writes its ELF with a zero-filled arena segment; `examples/owned-native/fresh.hthr`'s `echo_fresh` is certified, run, and exits 139 on a too-small arena. Its composed statement is `EndToEndArena` (`owned_end_to_end_arena`; the prophecy's spans chosen from the answer's heap by `Spans::prophesy`), which `echo_fresh`'s certificate states with `--deny-axioms`. `bytes_level_from_function_ir.hthr` already translates and lowers all `crates/linked` `EXPORTS.tsv` rows.
- **Settled consolidation (2026-12-05, `docs/native/optimizer-design.md`):**
  - Converge onto **`bytes_level` as the single canonical IR** (finish `translated_runs_as_old`, retire `FunctionIR`'s separate buffer/lowering half, keep pure word nodes inside `Compute`).
  - **Proved plan-replayer on `bytes_level` (PR #930 landed):** zero-axiom `replay_with_sound` (`bytes_level_replay.hthr`, `bytes_level_agree.hthr`) with keep / dead-node drop / registered word rules / 8-byte forwarding / dead-store drop, baseline searcher with `search_accepted`, and `Heap::Apart` + `Heap::Same` congruence (`bytes_level_canonical.hthr`). **Wired into `compile-owned`** (on by default, `--no-optimize`): the certificate replays the search's plan written as a literal, `owned_end_to_end_replayed` carries `EndToEnd` across it, and constant folding, narrow (1/2/4-byte) forwarding, dead reloads and merged leaves landed (`lex_toks` 1277→1231 bytes, `wc_c` 1025→969, `uf_union` 451→439; `issues/bytes-level-passes.md`). Round 2: facts across `Seq`/`Branch` edges and past pointer steps, dead-branch pruning (`Prune`), CSE (`Reuse`), nested sequences merged (`lex_toks` →1211). Round 3: short jumps in `compile-owned` (`plan_short`), a known zero added as a copy and a known constant subtracted as the negated `ADD` immediate (`File::add_known`/`File::sub`), and planner coalescing (`plan_coalesced`): the six kernels shrink 8–37% (`memchr8` 134→84, `uf_find` 224→143, `sort_u64` 461→347, `lex_toks` 1211→980). Next: facts into loop bodies (LICM), shared exit arms / jump threading in the structured lowering, CSE modulo constants.
  - Clean up `bytes_level`'s inherited multi-width `Valuation()` wart (`issues/bytes-level-single-width-locals.md`) after cutover.
- **Next unlocks:**
  - Growable buffers over the arena (the arena's composed `EndToEndArena` landed: `issues/owned-fresh-arena-end-to-end.md`).
  - ✓ Small stack arrays (`List::on_stack`, `issues/owned-div-rem-and-stack-arrays.md` Part 2) and a zero-axiom CRC-32 drop-in `.o` (`examples/owned-native/crc.hthr`); next: packed-record follow-ups (`issues/owned-packed-records-followups.md`).
  - ✓ Hardware bit scans and counts: `BitVec::ctz`/`clz`/`popcount` with their laws (`bitvec_count.hthr`), `TZCNT`/`LZCNT`/`POPCNT` in the x86 model (checked against `as` and the processor), `Ctz`/`Clz`/`Popcount` FunctionIR operations with one-instruction rows, and `owned fn`'s `x.ctz()`/`x.clz()`/`x.popcount()` at every width with zero-axiom placement (`examples/owned-native/bitcount.hthr`: SWAR zero/match byte, bit length, Hamming distance).
  - ✓ **Collection API & verified data structures** (`docs/library/data-structures-api-design.md`): orthogonal plain-`extends` collection typeclasses (`collection_api.hthr`: `Member` vs `HasKey`, 1-param `Emptiness`/`HasEmpty`/`Clear`, `Lookup`, `Map`, `SeqRead`, `QueuePop`, `HandleAlloc`, `OrderedSeq`, `MinQueue`) with `GrindRule`s across 9 co-located baselines (`List`, `NatMap`, `AssocMap`, `BoundedList`, `RingBuffer`, generational ABA-safe `SlotMap`, `sets`-tactic `BitSet`, binary-search `SortedVec`, keyless Leftist `MinHeap`); Briggs–Torczon O(1) `SparseSet` (`lib/std/data/sparse_set.hthr`) with proved pure model + `owned fn` kernels (`sparse_has`/`sparse_insert`/`sparse_remove`) compiled to zero-axiom `EndToEnd` x86-64 (110B / 174B / 176B); and a **64-bit SWAR SwissTable** (`lib/std/data/swiss_swar.hthr` + `lib/std/data/swiss_table.hthr`) with carry-free 8-way SWAR control-word matching + hardware `TZCNT` (`ctz() >> 3`) bitmask iteration, proved triangular-probing bijection over `2^m` groups, Abseil tombstone-avoiding deletion soundness, `collection_api` instances + `GrindRule`s, and all 10 `owned fn` kernels compiled to zero-axiom `EndToEnd` x86-64 (`swiss_scan_group` 537B, `swiss_find_slot` 1046B, `swiss_has` 1116B, `swiss_get_or` 1193B, `swiss_probe_insert` 1125B, `swiss_commit_insert` 780B, `swiss_remove` 1606B, `swiss_clear` 84B). Next: Eytzinger binary search, compressed e-graph (`docs/surveys/verified-high-perf-data-structures-survey.md`).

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
         │                                ├── D2c census pack (✓ 32-bit imm/shift/NOT/NEG, byte CMP/TEST, IMUL imm: 9 → 18 of 39 GCC 13 lib/-shaped leaves lift)
         │                                ├── Next: memory ALU operands, ADC/SBB, the 66 prefix, word MOVZX, LEA32 (the census's remaining ranks)
         │                                └── Later: SSE/AVX, Linux-kernel ABI (-mno-red-zone)
         │                                      │
         └──────────────┬───────────────────────┘
                        ▼
             [Equivalence & Bug-Finding]
               ├── Mode 1 (Spec-in-the-Middle):
               │     ├── Straight-line leaf (D3 ✓: max_u64 closed in 1 line by bv_decide + auto counterexample witness, PR #927)
               │     ├── Looping buffer functions (D3-loops ✓: GCC sum_bytes, PR #929; GCC's rotated memchr-shaped first_index meets D0 memchr8 over the x86_64_loop_runs leaf layer; GCC's strlen meets memchr8(xs, 0) by the x86_64_walk tactic, no offsets named; next adler32's proof, invariant inference)
               │     └── Automated counterexamples (✓ straight-line via bv_decide; next concrete-run loop witnesses)
               ├── Mode 2 (DDEC / Semantic Program Alignment, D4):
               │     └── Trace-guided cutpoint invariants + CEGAR for complex C functions without hand-written specs
               └── Verification Explorer (D5 ✓ `heather audit-obj` — strictly honest trust-boundary census):
                     └── Proved Drop-in / Lifted (bytes only, no contract) / Gray (relocations, unmodeled opcodes/ABI) ✓; Bug-Refuted (concrete-run witnesses) next
```

### Status Snapshot
- **Done:** D0 (`memchr` interposed on libc + `sort_u64`), D1 (`heather lift-obj` checked through `assemble` by `refl`), D2 (94 x86 forms), D3 straight-line (`mode1.hthr` closed via `by bv_decide()` + automatic counterexample refutation, PR #927), D2b (byte-memory operands, `Alu32Rex`, NOPs: GCC byte-scan loops lift, PR #929), D3-loops (GCC's looping `sum_bytes` meets `owned fn sum_bytes`, PR #929; then GCC's rotated two-exit `first_index` meets D0's `owned fn memchr8` through `x86_64_loop_runs.hthr`'s reusable leaf layer, zero axioms, inverted-compare control refused), D5 explorer (`heather audit-obj <file.o | dir>`: proved only where a declared proof checks with `--deny-axioms` over the bytes, lifted reported as bytes only, a gray census of relocations / unmodelled opcodes / ABI features / external jumps, and a model & trust-boundary footer; table, `--json`, `--tsv`), D2c (a 39-routine GCC 13 census drives 32-bit immediate/shift/unary, byte CMP/TEST and IMUL-imm forms: 18 lift, 21 stay gray by first refusal) and the `x86_64_walk` tactic (GCC's `strlen` proved drop-in against `memchr8` without naming an item's offset; newline variant refused).
- **Next unlocks:**
  - Invariant inference for the leaf layer (D4), so a new layout needs no hand-written loop proof (the walk tactic already removes offsets and items); the census's remaining gray ranks: memory ALU operands, ADC/SBB, the 66 prefix, word MOVZX, LEA32.
  - Concrete-run counterexamples for loops (the explorer's Bug-Refuted class: a buggy loop is refused structurally today, not with a witness).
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
- **Done:** `tac-in-heather` (~30k LOC in `lib/std/tactic/`), `blackboard.hthr` + 10 micro-solvers, `cs_grind`, `induct_grind` / **`auto_induct` v2** (automatic functional induction + generalization in `solver_induct.hthr`/`solver_push_inv.hthr`, compressing 16 proofs across `BitSet`/`SortedVec`/`SlotMap`/`AssocMap`), **zero-axiom `∥P∥` Squash ergonomics** (`crates/elab/src/rewrite/squash.rs`: `rewrite`/`simp_only`/`cong`/`cs_grind` modulo `∥P∥`, auto-lifting `∥P∥` hypotheses, `:= infer` wrap/recover, cutting 101 net lines across `RingBuffer`/`BoundedList`/`SortedVec`/`SlotMap`), `omega`/`bv_omega`/`bv_decide`/`ring`/`linarith`/`simp`/`calc`, `register def` + `registered(T)` (used by `mono` and `cs_grind`), `cases h`, zero-axiom `EGraph::add_den`/`ematch_at`.
- **Settled architecture (`docs/tactics/tactic-reflection-and-snapshot-design.md`, 2026-12-05):**
  - Batched `Snapshot` request in `Tac` (1 host call → hash-consed term DAG, killing per-node round-trip overhead).
  - Shared Reflection & `AtomTable` kit in `lib/std/tactic/` (canonical `AtomId` reification insulating decision procedures from `Expr`/implicit/binder/spelling quirks) + proof-by-reflection (`decide_sound`) for compact proof terms (`issues/certificates-as-terms.md`).
  - Port core tactic engines (`EGraph`/`grind`, `simp`, `omega`/CutSat, `Wp`) into Heather so they can be proved and then compiled natively via `crates/linked` as a real compiler/optimizer dogfooding flywheel.
- **Landed (2026-12-05 – 2026-12-09):**
  - `Snapshot(roots, depth, budget)` in `Tac` + `lib/std/tactic/reflect_kit.hthr` (`AtomTable`, `env_at`, `Decider::close`, `reflect_close`) + `by bool_taut()` (`lib/std/tactic/bool_taut.hthr`).
  - **HGrind Phases 1–3b + Full `cs_grind` Cutover & Old Blackboard Retirement (`e40c042ec`+):**
    - Modularized `cutsat` (5 files: `cutsat_solver`, `cutsat_refs`, `cutsat_reify`, `cutsat_diag`, `cutsat` facade + `cutsat_cert` + 19.4 KB `cutsat_solve.s`) and `hgrind` (5 files: `hgrind_core`, `hgrind_arith`, `hgrind_ematch`, `hgrind_split`, 39-LOC `hgrind` facade + 12.2 KB `cc_solve.s`), both cleanly exported from `tactics.hthr` with zero shadowing and 100% `import … for tactics;`-clean proof combinators.
    - Built-in failure diagnostics: CutSat differential `ℤ` vs `BitVec(w)` overflow/underflow vs missing-bound witnesses (`cutsat_diag.hthr`, 8 refusal tests) and HGrind minimal missing bridge + surviving branch path + CutSat model notes (12 refusal tests).
    - Cut `cs_grind`, `cs_grind_with`, `push_inv`, and `induct_grind` over onto `hgrind` + `solver_mem` across all 30/30 in-scope production & test files, **deleting 9 obsolete Heather modules (5,276 LOC)** (`blackboard.hthr`, `solver_{adt,bool,bv,coll,inj,lens,rules,seq}.hthr`) and **Rust `crates/elab/src/blackboard.rs` (~3,290 LOC total across `blackboard.rs`, `host.rs`, `rewrite/squash.rs`, `tactic.hthr` tag 48)**.
    - **Retired legacy `lib/std/tactic/grind.hthr` (~3,375 LOC → 74-LOC facade over `hgrind_split`)** (`issues/hgrind-retire-legacy-grind.md`, closed): closed parity gaps (`Req::RingEq`, `grind_by`/`grind_report`, `CoTree::obs` codata, `Defeq`-modulo near-E-matching, CC stand-in premise discharge, hidden default-arg hole unification, `Succ` `eq_succ_inj`), fixed `Host` `Defeq`/`Whnf`/`Unfold` to enforce `interface fn` withholding via `gate_oracle`, and verified all 4 remaining production callers + 15 test suites (19/19 green).
    - **Verified computational replacement (`csimp theorem`)** (`issues/csimp-verified-computational-replacement.md`, closed): kernel-checked `csimp theorem` declarations redirect `crates/run` / tactic VM / `heather eval` calls transparently (with `List::rev_eq_rev_fast` making `List::rev` $O(N)$ automatically) while leaving trusted `crates/kernel` untouched.
    - **Unified `hgrind` proof-power push** (`issues/hgrind-proof-power-conjunctions-and-splits.md`, closed; `issues/rule-fire-inner-scrutinee-split.md` & `issues/padded-read-projection-grind-budget.md`, closed): recursive `∧` rule decomposition, contrapositive injectivity, modulo-CC `HMatch` + `Or`/`And` premise discharge, scrutinee-first splitting + prop-goal CC transport, `Wf::rec` double-unfold & `PSSplitStep` `Equation` unfolding (`sound_vd.hthr`), and exact-hint short-circuit in `solver_push_inv.hthr` — converting `bytes_memory.hthr`'s `load_ref_renames`/`copy_renames`, `sound_write.hthr`'s 5 `env_lvl_set_*`/`renv_lvl_set_*` lemmas, and `owned_union_find_tests.hthr`'s `uf_link_len`/`ends_into`/`ends_not_lo` to 1-line `by cs_grind()` / `by hgrind_with(...)`.
    - **Heather `cutsat` Stage 1 subsumption gaps closed** (`issues/omega-bv-omega-cutsat-subsumption.md` Stage 1; `issues/cutsat-first-class-relations.md`, closed): snapshot-deduplicated wave-BFS user word-definition unfolding (`unfold_waves` + `SMatch` iota `unfold` + `word_of_nat`/`bv_toNat_ofNat_small`), first-class `Nat::Divides`/`Int::Divides`/`Nat::ModEq`/`Int::ModEq` reflection (`SDvdShrink`, `has_dvd_poly_mod`, `find_dvd_clash`), `Bool`-guard / `max` / `min` / `Int::div`/`mod` / `∨` / `∧` / `→` / `SMatch(Bool)` splitting, plus witness-checked `SDvdCutW`/`SDvdEq0`/`SSubstDvd`, strict-root `db_set`, and balanced `HypTree` (`refute_tree`) — proving 40-doubling `dec_raise` (`7.5s`) and `dec_line_state_start` (`10.4s`) with zero axioms.
- **[Compositional proof automation](tactics/compositional-automation.md) (2026-12-12).** T1–T4 and the quotation part of T5 are live. [Shared proof queries](../lib/std/tactic/proof_context.hthr) expose scoped theorem statements and checked applications. [Transition discovery](../lib/std/tactic/solver_transition.hthr) finds one prior invariant, compares its arguments, classifies local evidence and specializes relevant registered laws. `push_inv()` tries that path within 4,096 requests and keeps its existing fallback. All three SwissTable validity proofs now use that one call. [Tests](../lib/_tests/std/tactic/transition_tests.hthr) cover ambiguity, wrong indices, evidence direction, registration and rollback. Freshness now discharges uniqueness for a SwissTable insertion and a distinct list replacement. [Scoped quotation](tactics/compositional-automation.md#scoped-tactic-quotation) now handles the append and list induction rules with one matcher for live terms and snapshots. [Simplification](tactics/simp-design.md) discovers default laws inside matches and skips discovery when defaults are disabled. Native planning and opt-in proof defaults remain open.
- **Local proof transport (2026-12-12).** Heather's [`frame_from` and `frame_iff`](../lib/std/tactic/solver_frame.hthr) reuse proof fields and existential witnesses across updates using explicit pointwise equations. [SwissTable](../lib/std/data/swiss_table.hthr) uses them for update, insertion and deletion, [RingBuffer](../lib/std/data/ring_buffer.hthr) for `put`, and [SlotMap](../lib/std/data/slot_map.hthr) to reuse `sum_map_update_nth` for occupancy changes.
  - `via := [away]` discharges read conditions from the source record and local hypotheses. Insert and remove use one `frame_iff` each to preserve bindings at other keys. Remove also reuses the tag, uniqueness and probe proofs. [`List::project_put`](../lib/lang/ownership/owned_laws.hthr) preserves a projection across a write that agrees on that field.
  - `frame_cases` checks one hit per decision and passes all misses to the read laws. It replaces all seven manual group/lane splits in SwissTable insertion and removal. The two operations share `group_empty_before_write`, so each supplies only the argument for the written lane. `frame_rebuild` takes the new control and counter proofs and rebuilds the rest of the removal invariant from the old record.
  - Symmetric uniqueness and indexed invariants. The rebuild in `swiss_insert_fresh_valid` shares the group/lane decision across tag soundness, uniqueness and probe closure. When one read hits the write, the other supplies the coordinates of a forbidden old membership witness. This removes the local uniqueness lemma and its explicit `frame_cases` call. The tactic recognizes the two indices from the conclusion, so probe steps stay ordinary parameters. The [flat and paired tests](../lib/_tests/std/tactic/frame_from_tests.hthr) cap the rebuilds at 415 and 235 requests respectively.
  - `swiss_update_valid` went from 24,012 tactic requests at `27e145bc7` to 3,981 at `f1960e8d9` and 1,579 at `9e014f25f`. Across update, fresh insertion and removal the total went from 6,651 at `f1960e8d9` to 5,336 at `32865c72e` and 7,367 at `295fc1288` after automating the case splits. Sharing the decision and recognizing symmetry shortened fresh insertion by 19 lines and took the total to 7,500 (1,579 + 3,671 + 2,250). Automatic discovery at `339e7b352` took 8,448 (1,681 + 4,311 + 2,456), including discovery for the smaller `HasKeyAt` update. T4 removes nine more lines from insertion and takes 8,910 (1,681 + 4,773 + 2,456). Its insertion call to `push_inv()` uses 3,023 of 4,096 requests. The shared helper adds 122 once. Each request counts once regardless of its duration. To reproduce, check the module with `--cache`, then run `HEATHER_TACTIC_PROFILE=1 heather check --cache --only group_empty_before_write,swiss_update_valid,swiss_insert_fresh_valid,swiss_remove_present_valid lib/std/data/swiss_table.hthr` and sum the request counts across the tactic calls.
  - The [regression tests](../lib/_tests/std/tactic/frame_from_tests.hthr) bound two-way transport with a derived index inequality at 500 requests. Two writes and a paired group/lane decision each have a 130-request budget. The tests reject missing, circular, wrong-key and reversed evidence, bad hit proofs and chained implications.
- **Fixed induction inputs (2026-12-12).** [`auto_induct_with`](../lib/std/tactic/solver_induct.hthr) accepts `fixed := [bit]` to keep the bit position constant as [BitSet](../lib/std/data/bitset.hthr) recurses through words. Unrestricted generalization still has [binder scope failures](../issues/library-fails-from-source-bitvec-signed-omega.md).
- **Next unlocks:**
  - `bv_omega` now invokes Heather `cutsat`. The Rust word solver and term builder have been retired. [Stage 3](../issues/omega-bv-omega-cutsat-subsumption.md) covers shrinking ordinary Rust `omega` and removing the duplicate search implementation.
  - `Wp` / `Site::Finishes` loop-proof tactic for looping x86 / foreign binaries (`issues/wp-obligation-tactic.md`).
  - Goal merging for deferred/accumulative obligations (`docs/tactics/goal-merging-design.md`), differential counterexample diagnostics (`issues/tactics-differential-counterexample-diagnostics.md`), and finishing `registered(T)` migration (`issues/automation-lemma-registries.md`).

---

## 4. Downstream Horizons (Sitting on Top of 1–3)

- **Mathematics (`steady`):** Binary floats + P3109 are already strong (`float-values`/`rounding`/`error`/`arith`/`eft`/`reals`/`p3109` done). Main pulls: `math-classes` (settled algebra/order hierarchy), `math-finite` (big ops / `Fin`), `math-reals` (analysis), `math-number-theory` (`ZMod`, crypto fields).
- **Independent Kernel Trust & Verified Bootstrap (`active`, [`docs/kernel/trust-and-bootstrap-status.md`](kernel/trust-and-bootstrap-status.md)):** Horizon 1 is **complete** on `master` (Gaps A1, A2, A3 closed): `K0` Rust + Lean 4 `k0_lean --max-level 3` (unconditional `checkEnv_sound` + `checkEnv_le3_consistent` in `CheckConsistency.lean`, 0 custom axioms), `bytes_level` `export-k0` audit (`tracks_runs_as` `1,117/1,117` `diff = 0`), upgraded `c0_high` + `c0_high_hoare`, 178 KB bare-metal `K0.5` ELF64 natively parsing raw `.k0` text via `k0_5_parse` wired into `_start` (`k0_5_parse_machine_sound`), zero-axiom `k0_alg` metatheory (`613/613` `diff = 0`), and zero-axiom end-to-end `k0_5_elf_sound` / `k0_5_elf_sound_le3` / `k0_5_elf_binary_complete` on `k0_5_elf_prog()` (`4,289/4,289` decls exported with `0` refused; ELF bridge `1,554/1,554` `diff = 0`). Next: trim K0 fuel on ~15 large `c0_high_hoare` proofs + add WHNF memoization to `K0.5`, verify `bytes_level_whole` under `K0`, and formalize `LeanTT` in Heather for proved `K0 ↔ LeanTT` transfer.
  - Rust and Lean K0 now compare heads before further unfolding. The [batched beta proof](../lib/c0/k0_batch.hthr) derives simultaneous substitution from ordinary K0 reduction. Rust and Lean agree on its 318-declaration cone. The [K0.5 machine-code cache proof](../issues/k0-5-whnf-conv-cache-and-fuel.md) is open.
- **Machine Learning (`next`, Wick) & GPU (`horizon`):** Pull from `math-float` + `math-finite` + `math-reals`, and GPU later pulls from `heather-in-heather`'s native/memory/optimizer stack.
- **Rust-in-Heather & Lean-in-Heather (`horizon`):** Pull directly from `heather-in-heather`'s ownership/memory model and `interaction-trees` (already done).

---

## 5. Current Cross-Cutting High-Leverage Nodes (Wave 6)

Work advancing **multiple** trees simultaneously right now:

1. **`Fresh` Stage 5 landed** (`issues/owned-io-fresh-buffers.md`: arena escape, `Alloc` emission, the arena's bytes-level and start statements, ELF arena `--arena`, certified self-allocating `echo_fresh`); and the arena's composed `EndToEndArena` (`issues/owned-fresh-arena-end-to-end.md`) — completes dynamic allocation in *Heather-in-Heather* and unlocks intricate verified data structures & self-hosted tools.
2. **Widen the `bytes_level` optimizer now wired into `compile-owned`** (`bytes_level_replay.hthr` / `bytes_level_search.hthr`: branch facts, pruning and CSE landed; next facts into loop bodies and LICM hoisting, CSE modulo constants, plus `FunctionIR` cutover prep) — makes `bytes_level` a real optimizing backend for every `owned fn`.
3. ✓ **Drop-in D3-loops automation + strictly honest D5 `audit-obj` Explorer** — landed: `x86_64_loop_runs.hthr`'s leaf layer (frame, RETs, decided JCCs, item-then-rest steps) proves GCC's rotated `first_index` meets `memchr8`; `heather audit-obj` reports Proved / Lifted (bytes only) / Gray with a census and the model's trust boundary. Then D2c (a GCC 13 census of 39 leaf routines; its top blockers modelled, 9 → 18 lifted) and the `x86_64_walk` tactic (GCC's `strlen` proved drop-in, shown so by `audit-obj --proofs`). Next here: D4 invariant inference, loop counterexamples, the census's memory-operand ranks.
4. ✓ **Small fixed stack arrays + verified pure-`owned fn` checksum drop-in `.o`** (`issues/owned-div-rem-and-stack-arrays.md` Part 2): `List::on_stack(v, N)` heading an entry's body, carved by the `.s` shim; `crc32` (examples/owned-native/crc.hthr) proved against the bitwise CRC-32 with no axioms and linked behind zlib's signature. Next: arrays in callees and recursion, SHA-256's schedule on the stack.
5. ✓ **HGrind Full Cutover + Old Blackboard Retirement + `owned fn` compiler leap (`e40c042ec`+)** — `by cutsat()` and `by hgrind()` are modularized into cohesive submodules, exported cleanly from `tactics.hthr` (zero shadowing, 100% `for tactics`-clean), equipped with differential `ℤ` vs `BitVec(w)` overflow witnesses and minimal-bridge / surviving-branch diagnostics, and now power all of `cs_grind` / `push_inv` / `induct_grind` (deleting **9 obsolete Heather modules, 5,276 LOC** + **Rust `blackboard.rs`, ~3,290 LOC**). `owned fn` also landed leaf inlining (2× faster `cc_solve`, -48% spills), compositional $O(N)$ `::checked`/`::placed`, dead `LoopState` schema trimming, and loop-outer `skip_branch_equations` (cold `cc_native` 22.0s / 60.9 MiB arena / 0 OOF). Next: **WP / Drop-in `.o` D4**, **`csimp theorem`** (`issues/csimp-verified-computational-replacement.md`), or **growable arena `Vec` / `FunctionIR` retirement**.
