# Native Compiler Architecture (Current State)

Last updated: **2026-12-05** (`26f77c9e4`, post-Wave 5).

A one-page map of Heather's **actual** native compilation pipelines today,
replacing the need to piece together state across the 40 historical design
notes and roadmaps in `docs/native/`. For high-level priorities and cross-area
dependencies, see [`docs/research-tree-map.md`](../research-tree-map.md).

---

## 1. The Stack at a Glance

```text
   (A) Primary Path: `owned fn`                        (B) Legacy Path: `runtime fn` (converging onto bytes_level)
   ────────────────────────────                        ───────────────────────────────────────────────────────────
   owned fn (lib/lang/ownership/owned.hthr)            runtime fn (lib/native/runtime/)
     │ reflect → Body / Stmt (level 1 meaning)           │ reflect → FunctionIR
     ▼                                                   ▼
   checker.hthr (zero-axiom check_sound → level 2)     function_ir_replay / optimize (plan replayer + RuleEntry)
     │                                                   │
     ▼                                                   ├──► (old) function_ir_lower ──► x86/ELF / crates/linked
   placement.hthr (zero-axiom placement_sound)           │       (being retired: issues/bytes-level-translation.md)
     │                                                   │
     │             ┌── bytes_level_from_function_ir ◄────┘  (already lowers all 17 crates/linked rows!)
     ▼             ▼
   ┌────────────────────────────────────────────────────────────────────────────┐
   │  CANONICAL IR: `bytes_level` (`lib/native/bytes_level/`)                   │
   │  • Pure word ops (`Compute` = FunctionIR word nodes)                       │
   │  • First-class references (`Loc`), byte `Heap`, `Load`/`Store`/`Offset`    │
   │  • Heap allocation (`Alloc`), plain loops, general recursion, Linux `Sys`  │
   │  • One fuel-monotone `run`, one refinement relation `Refines(p, q)`        │
   │  • Proved plan-replayer optimizer (`bytes_level_replay/search`, PR #930)   │
   └────────────────────────────────────────────────────────────────────────────┘
                                     │
                 untrusted register planner (`bytes_level_plan.hthr`)
                 checked by proved lowering (`bytes_level_lower.hthr`)
                                     │
                                     ▼
   ┌────────────────────────────────────────────────────────────────────────────┐
   │  x86-64 Machine Model & Contracts (`lib/std/arch/x86_64/`, `lib/std/os/`)  │
   │  • 120+ canonical GNU `as` forms (`x86_64.hthr`, `x86_64_memory_operand`)  │
   │  • Unconditional `EndToEnd` certificate (`owned_spec.hthr`, `spec_closed`) │
   │  • `linux_x86_64_wp.hthr` + `elf64.hthr` + coinductive `CoTree`/`Eutt`     │
   └────────────────────────────────────────────────────────────────────────────┘
         │                           │                            │
         ▼                           ▼                            ▼
   Static Linux ELF          System V `.s` / `.o`          Foreign `.o` Lifting
   (`compile-owned --elf`)   (`compile-owned --asm`,       (`heather lift-obj`:
   cat, untab, wc_c,         `crates/linked/generated/`    ELF bytes → `Prog`,
   self-allocating filters   via `OWNED.tsv` / `EXPORTS`   checked via `assemble`
   after Fresh Stage 5)      + libc drop-in `memchr`)      by `refl`, Mode 1 D3)
```

---

## 2. What Runs Natively Today (Zero Axioms)

| Surface / Artifact | Location | Verified Chain |
|---|---|---|
| **Linked Rust exports (`owned fn`)** | `crates/linked/generated/OWNED.tsv`, `owned.rs` (`uf_find`, `uf_union`) | `owned fn` → `placement` → `bytes_level` → `EndToEnd` + closed-form `SpecTotal` (`spec_closed.hthr`); safe Rust wrappers emitted only when `<p>_pres_total` is kernel-checked. |
| **Linked Rust exports (`runtime fn`)** | `crates/linked/generated/EXPORTS.tsv`, `exports.rs` (`sha256_*`, `sha512_*`, `scan_token`, `scan_tokens`, span helpers) | `runtime fn` → `FunctionIR` + plan-replayer optimizer → x86 `.s`. All 17 rows also translate and lower via `bytes_level_from_function_ir.hthr`. |
| **Drop-in C `.o` replacements** | `examples/owned-native/dropin.hthr` (`memchr8`), `nested.hthr` (`sort_u64`), `crates/cli/tests/native_dropin.rs` | `compile-owned --asm` → GNU `as` → `.o` linked behind libc's `memchr` signature (20k differential tests + `qsort` comparison). |
| **Foreign `.o` lifting & Mode 1 equivalence** | `crates/cli/src/lift_obj.rs`, `examples/owned-native/{mode1,mode1_loop}.hthr`, `crates/cli/tests/native_lift_obj.rs` | Real Ubuntu default-flag `gcc -O2` leaves & byte-scan loops lifted & checked through `assemble` by `refl`; straight-line Mode 1 (`max_u64` via `by bv_decide()` + auto counterexample) and looping Mode 1 (`sum_bytes` via `x86_64_loop_runs.hthr`). |
| **Imperative `owned fn` kernels & Linux ELF filters** | `examples/owned-native/{arith,filters,kernels,nested,records}.hthr` | Loops (`while`/`for`, auto-`decreases`), `xs[i]` auto-bounds, `/`/`%`, `.as_u8()` casts, flat enums, `match`, packed `List<Tok>`, `wc_c` / `cat` / `untab` static ELFs. |
| **Legacy GNU tool corpus** | `lib/native/native_tools.hthr` (`cat`, `head`, `yes`, `echo`, `tr`, `wc`) | `Source` → `native_compile*` → static ELF (regression corpus from `hih-tools`). |

---

## 3. Settled Direction & Where to Read Deeper

- **Single canonical IR (`bytes_level`):** Finish `translated_runs_as_old` (`issues/bytes-level-translation.md`) to retire `FunctionIR`'s separate lowering, move the proved plan-replayer optimizer onto `bytes_level` (`docs/native/optimizer-design.md`, `issues/bytes-level-passes.md`), and then simplify `bytes_level`'s inherited multi-width `Valuation()` wart (`issues/bytes-level-single-width-locals.md`).
- **Dynamic allocation (`Fresh`):** Stages 1–4 + Stage 5 half 1 landed (`ArenaConsistent` prophecy, `AllocCode` bump x86 claim, `Allocs`/`ArenaRoom` threaded through lowering facts); remaining Stage 5 wiring (`OutOfArena` escape, `Alloc` emission, ELF `.bss` `--arena`, self-allocating filter) is tracked in `issues/owned-io-fresh-buffers.md`.
- **Deep-dive living specs (authoritative):**
  - Principles: [`docs/compilation-vision.md`](../compilation-vision.md)
  - Ownership & 3-level stack: [`docs/language/ownership-design.md`](../language/ownership-design.md)
  - `compile-owned` CLI & certificates: [`docs/native/owned-native-cli.md`](owned-native-cli.md)
  - Proved optimizer design & consolidation: [`docs/native/optimizer-design.md`](optimizer-design.md)
  - Two-anchor verified drop-in `.o` design: [`docs/native/verified-drop-in-equivalence-design.md`](verified-drop-in-equivalence-design.md)
