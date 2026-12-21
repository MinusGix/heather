# K1-in-K1 Self-Hosting Plan (`lib/k1/`)

Last updated **2026-12-21**. Tracks the path from the initial `lib/k1/` self-hosting foundation (`KV` `58c81199c`) through **Rung 1 COMPLETE (`LG` `3fa055308`)** to a native, self-hosted, verified Heather K1 compiler (`heather-self`) written in Heather itself.

---

## 1. Current Baseline (Rung 1 Complete: `LG` `3fa055308`)

| Layer | Files | Decls | Thms | Status |
|---|---:|---:|---:|---|
| `lib/k1/kernel/` | 6 (`level`, `expr`, `decoder`, `encoder`, `check`, `laws`) | 305 | 70 | Full `K1\0\x02` decoder + child-first wire **encoder** (`encode` / `encode_wire`) + `check_decl` (defs, inductives, η-structs, coinductives), 0 axioms, standalone static ELF via `selfcheck_elf.rs` (`226` decls / `8,883` nodes). |
| `lib/k1/syntax/` | 5 (`token`, `lexer`, `ast`, `parser`, `fmt`) | 181 | 47 | Generic `<A, B>` lookahead & `::<...>`, grouped binders, ASCII/Unicode `→`, `let`/blocks/`if`/`if let`, list literals, qualified names, `namespace`, `match` with constructor fields/`with`/`generalizing`, canonical printer + round-trip proofs. |
| `lib/k1/elab/` | 11 (`env`, `terms`, `inference`, `case_base`, `cases`, `struct_cases`, `projections`, `rewrite`, `elab`, `pipeline`, `examples`) | 172 | 37 | Parameterized inductives & structs, first-order implicit argument inference, dependent `match` (`with (ih)` + `generalizing`), record projections, `J`-rewrite helper, checked declaration streams (`compile_source`). |
| `lib/k1/entry.hthr` | 1 | 8 | 2 | End-to-end `parse → elab → check → encode`, Rust differential suite (`k1_in_k1.rs`) replaying **all 258 non-import decls (294 slots)** across 5 real `std::core` files (`logic`, `bool`, `option`, `pair`, `result`) plus `List` and `kernel/{level,expr}` fragments with byte-for-byte wire equality against Rust! |

**Total:** `23` `.hthr` files, `666` source decls, `156` theorems (up from `14` files / `448` decls / `109` theorems), `0` axioms.

---

## 2. Remaining Gaps to Rung 2 & Self-Hosting

1. **Full Surface & Elab Parity (`lib/k1/syntax/`, `lib/k1/elab/`):**
   - Remaining features outside the Rung 1 checked fragment: explicit self-calls, nested patterns, infix arithmetic, `codata` lowering, higher-order unification / universe generalization, indexed families, and diagnostic recovery (current term elab depth budget: `128`).
   - *Key simplification:* `lib/k1/`'s own source stays tactic-free (`no decreases / typeclasses / tactics` needed for Stage 1 bootstrap).
2. **Multi-File `import` Driver & Fast Data Structures (`lib/k1/modules/`):**
   - Topological `import` / `export` / `namespace` driver across multiple files (currently Rust drives source boundaries and import order in `core_in_order`).
   - Replace linear linked-list env/name lookups and interning with verified maps/trees from `lib/std/data/` (`patricia`, `wbtree`, `swiss_table`) for O(N log N) checking on multi-thousand-line modules.
3. **Native Execution via `k1-codegen`:**
   - Compile `lib/k1/` through `heather-k1-codegen` + a ~50-line C host shim (reads `.hthr` files from `argv` → calls Heather `compile_project()` → writes `.k1w` wire bytes out) to produce a fast native binary `heather-self` with zero kernel changes.

---

## 3. Three-Rung Self-Hosting Ladder

### Rung 1 — Real-Module Frontend & Core Elaborator *(DONE: `LG` `3fa055308`)*
- **Landed:**
  - `lib/k1/syntax/`: generic `<A, B>` & `::<...>`, grouped binders `a, b: T`, `let` / blocks / `if` / `if let`, list literals `[a, b]`, unicode `→`, `match ... generalizing (...)` + `with (ih)` + constructor args, multi-decl `namespace`, qualified paths `A::b`.
  - `lib/k1/elab/`: parameterized inductives & structs (constructors, recursors, η-struct projections), dependent `match` lowering (`with (ih)`, `generalizing`, record matches), `let`/block lowering, and first-order implicit argument unification (`inference.hthr`).
  - `lib/k1/kernel/`: `K1\0\x02` wire encoder (`encoder.hthr`) + structural round-trip & admission proofs.
- **Verified Exit Criteria:**
  - `core_in_order` carries one checked Heather environment across **all 5 real `lib/std/core/` modules** (`logic` 67, `bool` 149, `option` 29, `pair` 3, `result` 10 → **258 non-import decls, 294 slots**) plus `List` and `lib/k1/kernel/{level,expr}.hthr` fragments with **0 axioms** and **byte-for-byte `K1\0\x02` wire equality** against Rust `syntax-v2` + `elab-v2-arena` + `k1` replay!

### Rung 2 — Multi-File Native Bootstrap & Stage 1 → Stage 2 Fixpoint
- **Deliverables:**
  - `lib/k1/modules/`: topological multi-file `import` / `export` / `namespace` driver backed by verified maps (`std::data::map` / `std::data::tree`).
  - Native C99 host shim compiling `lib/k1/` through `heather-k1-codegen` into a standalone native binary `heather-self`.
- **Exit Criteria:**
  - Native `heather-self` compiles and checks **all of `lib/k1/` itself** (`kernel/`, `syntax/`, `elab/`, `modules/`) from source and emits valid `K1\0\x02` wire checked by both Rust `k1`/`k1-arena` and `lib/k1/kernel/check.hthr`.
  - **Stage 1 → Stage 2 fixpoint:** `heather-self` compiled by Rust `heather` produces byte-identical `.k1w` output to `heather-self` compiled by itself.

### Rung 3 — Verified Self-Hosted Compiler
- **Deliverables:**
  - Formal soundness proofs in `lib/k1/kernel/laws.hthr` connecting `check_decl` and `decoder` to the formal K1 typing & conversion rules inside Heather itself.
  - Optional: add typeclass search, tactics (`omega`/`ring`/`simp`), and a Heather-in-Heather `k1-codegen` C99 emitter on top of verified data structures (`egraph`, `swiss_table`, `patricia`, `parse`).
- **Exit Criteria:**
  - Self-hosting, machine-checked K1 compiler written in Heather with zero axioms.
