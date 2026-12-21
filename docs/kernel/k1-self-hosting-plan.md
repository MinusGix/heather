# K1-in-K1 Self-Hosting Plan (`lib/k1/`)

Last updated **2026-12-21**. Tracks the path from the initial `lib/k1/` self-hosting foundation (`KV` `58c81199c`) to a native, self-hosted, verified Heather K1 compiler (`heather-self`) written in Heather itself.

---

## 1. Current Baseline (`KV` `58c81199c` + `LA` `7d431d18f`)

| Layer | Files | Decls | Thms | Status |
|---|---:|---:|---:|---|
| `lib/k1/kernel/` | 5 (`level`, `expr`, `decoder`, `check`, `laws`) | 253 | 60 | Full `K1\0\x02` decoder + `check_decl` (defs, inductives, η-structs, coinductives), 0 axioms, compiled to standalone static ELF via `selfcheck_elf.rs` (`226` decls / `8,883` nodes). |
| `lib/k1/syntax/` | 5 (`token`, `lexer`, `ast`, `parser`, `fmt`) | 115 | 32 | ASCII lexer, Pratt expr parser, decl parser & formatter for minimal subset. |
| `lib/k1/elab/` | 3 (`env`, `elab`, `pipeline`) | 77 | 17 | Monomorphic annotated `fn`/`theorem`/unindexed `inductive`/`struct`, typed lambdas, `Pi`/`Sigma`, `Refl`/`J`, `Nat` literals, constant-motive `Zero`/`Succ` & nullary enum `match`. |
| `lib/k1/entry.hthr` | 1 | 3 | 0 | End-to-end `parse → elab → check`, 12-program Rust differential suite (`k1_in_k1.rs`), `146.6 ms` warm (`2,243` decls, `0` axioms). |

**Total:** `14` `.hthr` files, `448` decls, `109` theorems, `0` axioms.

---

## 2. Four Concrete Gaps to Self-Hosting

1. **Surface & Lexer Parity (`lib/k1/syntax/`):**
   - Option C `List<Nat>` generic angle brackets, `match ... with (ih)` / `generalizing (...)`, `let` / blocks / `if` / `if let`, list literals `[a, b]`, char/string literals, unicode `→`, grouped binders `a, b: T`, `priv`/`export`/`interface fn`, multi-decl `namespace`, qualified paths `A::b`.
2. **Core Elaborator Parity (`lib/k1/elab/`):**
   - **Parameterized inductives & structs** (`Option<A>`, `List<A>`, `Pair<A, B>` — currently monomorphic-only).
   - **General `match` lowering** (recursive `with (ih)`, `generalizing`, constructor arguments, dependent motives).
   - **Decl-scoped metavariables & basic unification** for implicit `<A>` type arguments and universe levels.
   - **`let`/block lowering, infix operator desugaring, and `codata`.**
   - *Key simplification:* `lib/k1/`'s own source does **not** need tactics, `decreases`, or typeclass search to self-host Stage 1; keeping `lib/k1/` tactic-free cuts bootstrap work ~5×.
3. **Multi-File `import`, `K1\0\x02` Wire Encoder & Fast Data Structures (`lib/k1/modules/`):**
   - Wire encoder (`encoder.hthr`) matching `decoder.hthr` and Rust `k1::wire` (`K1\0\x02`).
   - Topological `import` + `namespace` driver across multiple files.
   - Replace linear linked-list env/name lookups with verified maps/trees from `lib/std/data/` (`patricia`, `wbtree`, `swiss_table`) for O(N log N) checking on multi-thousand-line modules.
4. **Native Execution via `k1-codegen`:**
   - Compile `lib/k1/` through `heather-k1-codegen` + a ~50-line C host shim (reads `.hthr` files from `argv` → calls Heather `compile_project()` → writes `.k1w` wire bytes out) to produce a fast native binary `heather-self` with zero kernel changes.

---

## 3. Three-Rung Self-Hosting Ladder

### Rung 1 — Real-Module Frontend & Core Elaborator *(in flight: lane `LG`)*
- **Deliverables:**
  - `lib/k1/syntax/`: generic `<A, B>` angle brackets, grouped binders `a, b: T`, `let` / blocks / `if` / `if let`, list literals `[a, b]`, unicode `→`, `match ... generalizing (...)` + `with (ih)` + constructor args, multi-decl `namespace`, qualified paths `A::b`.
  - `lib/k1/elab/`: parameterized inductives & structs (emitting constructors, recursors, and η-struct projections), general `match` lowering (including recursive `with (ih)`, `generalizing`, and dependent motives), `let`/block lowering, and decl-scoped metavariable unification for implicit `<A>` arguments.
  - `lib/k1/kernel/`: `K1\0\x02` wire encoder (`encoder.hthr`) + round-trip theorem (`decode(encode(d)) == ok(d)` on concrete & structural cases).
- **Exit Criteria:**
  - `lib/k1/` parses, elaborates, and checks **real `lib/std/core/` modules** (`logic`, `bool`, `option`, `pair`, `result`) and **`lib/k1/kernel/{level,expr}.hthr`** (single-module or concatenated) with **0 axioms**!
  - Expanded Rust differential suite in `crates/k1-corpus/tests/k1_in_k1.rs` comparing parsed ASTs, elaborated types, checked signatures, and encoded `K1\0\x02` bytes against Rust `syntax-v2` + `elab-v2-arena` + `k1`.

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
