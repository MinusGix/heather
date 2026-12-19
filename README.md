<p align="center">
  <picture>
    <source media="(prefers-color-scheme: dark)" srcset="docs/images/heather-logo-dark.png">
    <source media="(prefers-color-scheme: light)" srcset="docs/images/heather-logo-light.png">
    <img alt="Heather" src="docs/images/heather-logo-light.png" width="560">
  </picture>
</p>

**Heather** is a dependently typed systems programming language and theorem prover. You write programs, specifications, and proofs in one language, and compile directly to x86-64 machine code with a kernel-checked proof that the emitted bytes compute your function—with no unverified optimizing backend in between.

Every Heather code snippet below is taken from live files in this repository and kept in step by CI ([`crates/cli/tests/readme.rs`](crates/cli/tests/readme.rs)).

> [!NOTE]
> **Status & scope:** Heather targets x86-64 Linux and compiles through its own verified stack—from a dependently typed core through an optimizing native compiler down to x86-64 assembly and ELF binaries, alongside a foreign `.o` lifter and a standard library of math and systems proofs. An independent minimal kernel (`K0`) is already proved sound and consistent in Lean 4; bringing the full optimizing pipeline into `K0` and building bidirectional Lean 4 export/import are active work. See [How Heather Earns Your Trust](docs/how-heather-earns-trust.md) and the [capability map](docs/research-tree-map.md).

## Why one language, down to the bytes

Most verification stacks split code and proof across two worlds: a systems language compiled by an unverified optimizing compiler (LLVM or GCC), and an external proof assistant fed by an extractor. If the optimizer miscompiles a loop or the extractor drifts from the compiler, the proof no longer describes the binary that runs.

Heather closes that gap by putting the program, its specification, its compiler, and its optimizer rules in one language—and checking every proof before bytes are emitted:

| | Systems compiler (`gcc` / `rustc`) | Source-level verifier (IR → prover) | **Heather** |
| :--- | :--- | :--- | :--- |
| **Contract surface** | Types | Types + external specs | Dependent types, specifications, and proofs in one file |
| **Optimizer & backend** | Trusted (LLVM / GCC) | Trusted (LLVM / GCC) | Untrusted search & planning, **kernel-checked down to x86-64 bytes** |
| **Runtime cost of proofs** | — | External | **Zero** — erased proof parameters take no registers and emit no checks |
| **Existing C `.o` files** | Linked unchecked | Axiomatized | Lifted from ELF bytes (verified via encoder by `refl`) & audited (`audit-obj`) |
| **Trust anchor** | Entire compiler | Prover + extractor + backend | Small proof checker + x86-64/Linux model (with Lean 4-verified `K0` core) |

---

## Verified native code (`owned fn`)

An `owned fn` writes ordinary imperative systems code—loops, mutable buffers, stack arrays, hardware bit operations—and compiles through Heather's optimizing pipeline to a static Linux ELF or a System V `.s` object file you can link from C or Rust.

Here is `memchr8`, the verified core of a drop-in libc `memchr`, alongside its behavioral contract ([`examples/owned-native/dropin.hthr`](examples/owned-native/dropin.hthr)). Termination of the `while` loop is inferred automatically:

<!-- checked: examples/owned-native/dropin.hthr -->
```rust
owned fn memchr8(s: List<u8>, c: u8, n: u64) → u64 {
    let mut i: u64 = 0;
    while i < n && i < s.len_u64() {
        if s[i] == c {
            break;
        }
        i += 1;
    }
    i
}

theorem memchr8_none_before(s: List<u8>, c: u8, n: u64, fits: s.len().fits(64),
    j: Nat, before: j < memchr8(s, c, n).toNat(), in_s: j < s.len()):
    s[j] ≠ c { … }

theorem memchr8_hit(s: List<u8>, c: u8, n: u64, fits: s.len().fits(64),
    stopped: memchr8(s, c, n) < n, in_s: memchr8(s, c, n).toNat() < s.len()):
    s[memchr8(s, c, n)] = c { … }
```

Compiling with `compile-owned` optimizes, lowers, kernel-checks an unconditional end-to-end certificate from source to x86-64 bytes, and emits a System V assembly file with its C declaration:

```sh
heather compile-owned examples/owned-native/dropin.hthr memchr8 --asm memchr8.s
as memchr8.s -o memchr8.o
cc client.c memchr_abi.c memchr8.o
```

### Proofs disappear at runtime

Compare a runtime bounds check with a proof-checked read ([`examples/owned-native/erased.hthr`](examples/owned-native/erased.hthr)). Without a proof parameter, compiled code must compare `i` against the buffer length at run time; with `h: i.toNat() < xs.len()`, Heather discharges `xs[i]` at compile time and erases `h` completely—zero registers, no branch, just a bare load:

<!-- checked: examples/owned-native/erased.hthr -->
```rust
// Runtime-checked read: no proof parameter, so compiled code must test `i < xs.len()` at run time.
owned fn get_checked(xs: List<u64>, i: u64) → u64 {
    if i < xs.len_u64() {
        xs[i]
    } else {
        0
    }
}

// `xs[i]` requires a proof that `i` is in bounds; Heather automatically
// finds `h` in scope and erases it at compile time (zero registers, no branch).
owned fn get_unchecked(xs: List<u64>, i: u64, h: i.toNat() < xs.len()) → u64 {
    xs[i]
}
```

---

## Real systems code, proved end to end

Heather handles fixed-width overflow subtleties, stack-allocated tables, low-level data structures, dynamic arena allocation, and Linux syscalls.

**Binary search & the classic midpoint overflow bug** ([`examples/binary-search/search.hthr`](examples/binary-search/search.hthr)): `(lo + hi) / 2` silently overflows on machine words—the bug Joshua Bloch found in the JDK's binary search after nine years. Heather's bit-vector arithmetic solver `bv_omega` proves the safe midpoint stays in bounds, and exhibits a concrete witness where the naive formula wraps below `lo`:

<!-- checked: examples/binary-search/search.hthr -->
```rust
// The safe midpoint `lo + (hi - lo) / 2` always stays in `[lo, hi)`.
theorem midpoint_in_range(lo, hi: u64, h: lo < hi):
    lo <= lo + (hi - lo) / 2 ∧ lo + (hi - lo) / 2 < hi {
    ⟨bv_omega, bv_omega⟩
}

// The naive `(lo + hi) / 2` can overflow and wrap below `lo`
// (the bug Joshua Bloch found in the JDK's binary search in 2006).
theorem naive_midpoint_escapes():
    ∃ lo: u64, ∃ hi: u64, lo < hi ∧ (lo + hi) / 2 < lo {
    let max: u64 = BitVec::max_value();
    let half: u64 = max / 2 + 1;
    ⟨half, ⟨half + 1, ⟨bv_omega, bv_omega⟩⟩⟩
}
```

**Drop-in CRC-32 with a stack-allocated lookup table** ([`examples/owned-native/crc.hthr`](examples/owned-native/crc.hthr)) carves its 256-word table on the stack (`List::on_stack`), proves equivalence to textbook bitwise CRC-32 with zero axioms, and links behind zlib's `crc32_z` signature:

<!-- checked: examples/owned-native/crc.hthr -->
```rust
// The entry: zlib's pre- and post-inversion around the table walk.
owned fn crc32(crc: u32, s: List<u8>) → u32 {
    let mut t = List::on_stack(0u32, 256);
    crc_table(&mut t);
    crc_update(t, s, crc.bxor(4294967295)).bxor(4294967295)
}

// The code computes the specification.
theorem crc32_correct(crc: u32, s: List<u8>): crc32(crc, s) = crc32_spec(crc, s) { … }
```

Also proved and compiled in this repository:
- **64-bit SWAR `SwissTable`** ([`lib/std/data/swiss_table.hthr`](lib/std/data/swiss_table.hthr)) — 8-slot control words, carry-free SWAR probing with hardware `TZCNT`, triangular-probing bijection over `2^m` groups, tombstone-avoiding deletion, and verified `owned fn` kernels.
- **Briggs–Torczon `SparseSet`** ([`lib/std/data/sparse_set.hthr`](lib/std/data/sparse_set.hthr)) — O(1) membership, insertion, and removal compiled to certified x86-64.
- **In-place insertion sort** ([`examples/sort/sort.hthr`](examples/sort/sort.hthr), [`examples/owned-native/nested.hthr`](examples/owned-native/nested.hthr)) — proved sorted and a permutation of its input.
- **Arena-allocating Linux ELFs** ([`examples/owned-native/fresh.hthr`](examples/owned-native/fresh.hthr), [`examples/owned-native/filters.hthr`](examples/owned-native/filters.hthr)) — `echo_fresh`, `cat`, `untab`, and `wc_c` compiled to standalone zero-libc Linux ELF64 binaries over Linux syscalls.
- **SHA-256 / SHA-512 & Heather's own lexer scanner** ([`lib/native/crypto/`](lib/native/crypto/), [`lib/lang/lexer/`](lib/lang/lexer/), [`crates/linked/`](crates/linked/)) — FIPS 180-4 proved streaming hashes and a verified token scanner linked directly into Rust.

---

## Lifting and auditing existing C object files

Replacing legacy C doesn't require trusting an informal translation. Take ordinary C compiled with `gcc -O2`—such as `first_index` from [`audit.c`](crates/cli/tests/fixtures/lift_obj/audit.c) or `k_strlen` from [`census.c`](crates/cli/tests/fixtures/lift_obj/census.c):

```c
// Compiled by `gcc -O2` to an ordinary `.o` file:
size_t first_index(const uint8_t *p, size_t n, uint8_t c) {
    size_t i = 0;
    while (i < n && p[i] != c) i++;
    return i;
}

size_t k_strlen(const char *s) {
    const char *p = s;
    while (*p) p++;
    return p - s;
}
```

Heather lifts GCC's compiled x86-64 bytes directly out of the `.o` file (`heather lift-obj`), **proves by reflexivity (`refl`)** that re-assembling the lifted instructions reproduces the exact object bytes, and proves that the foreign object returns the exact same answer as Heather's `memchr8` (`memchr8(xs, c, len)` and `memchr8(xs, 0, len)` respectively)—with zero axioms ([`c_find_mode1.hthr`](crates/cli/tests/fixtures/lift_obj/c_find_mode1.hthr), [`c_strlen_mode1.hthr`](crates/cli/tests/fixtures/lift_obj/c_strlen_mode1.hthr)):

<!-- checked: crates/cli/tests/fixtures/lift_obj/c_strlen_mode1.hthr -->
```rust
theorem c_strlen_refines<M>(fetch: FetchAccess<M>, data: ByteReadAccess<M>, origin: BitVec(64), stack: Stack<M>(fetch, data), xs: List<BitVec(8)>):
    c_strlen_site<M>(fetch, data, origin).Returns(stack, 0, λ _ s => c_strlen_pre(data, xs, s),
        λ _ s t => (read_gpr(Rax, t.gprs) = memchr8(xs, c_strlen_nul(), BitVec::ofNat(xs.len()))) ∧ (callee_kept(s.gprs, t.gprs) ∧ (t.memory = s.memory))) { … }
```

Equally important, mismatches fail closed: in CI's negative controls ([`native_lift_obj.rs`](crates/cli/tests/native_lift_obj.rs)), mutating the C code—stopping `k_strlen` at `'\n'` instead of `'\0'`, dropping the last byte of `first_index`, or inverting the comparison in `max_u64`—causes Heather to refuse the proof (and for straight-line functions like `max_u64`, `bv_decide` automatically produces a concrete counterexample witness).

`heather audit-obj` scans one or more `.o` files and prints an honest trust-boundary census—marking a symbol **Proved** only when a declared proof checks with `--deny-axioms` over those exact bytes, separating **Lifted (bytes only, no contract)** from **Gray** (relocations, unmodeled opcodes, or ABI features):

```sh
heather lift-obj foo.o first_index -o c_find.hthr --name c_find
heather audit-obj foo.o --proofs ./proofs
```

---

## Optimizer rules are theorems

Heather's optimizer never rewrites code on trust. In `compile-owned`, an untrusted searcher proposes a rewrite plan (constant folding, narrow forwarding, branch facts, dead-branch pruning, CSE, short jumps, register coalescing) and a proved plan-replayer ([`bytes_level_replay.hthr`](lib/native/bytes_level/bytes_level_replay.hthr)) checks every step against the kernel.

Rules themselves are ordinary theorems marked `rule`, and any program can register its own ([`examples/x86-native/own_rule.hthr`](examples/x86-native/own_rule.hthr)):

<!-- checked: examples/x86-native/own_rule.hthr -->
```rust
// `BitVec(w)` is parametric in bit width (`u8`, `u16`, `u32`, `u64`, …),
// so this single theorem automatically generalizes across every word size.
rule theorem sub_self({w: Nat}, a: BitVec(w)): a - a = 0 { ring }

runtime fn first_and_nothing(s: List<u8>, n: u64) → u64 {
    if h: 0 < n {
        s.byte_within(n, 0).zero_extend(56) + (n - n)
    } else {
        0
    }
}
```

```sh
heather compile-x86 --explain-optimizer examples/x86-native/own_rule.hthr first_and_nothing -o own_rule.s
```

```text
  …
  t9 = t1 - t1 = 0   by sub_self
  t10 = t8 + 0 = t8   by add_zero
```

The compiler uses `sub_self`'s proof to justify the rewrite, so a user-supplied rule can never miscompile a program ([optimizer design](docs/native/optimizer-design.md)).

---

## General mathematics

Heather is also a general-purpose dependent theorem prover with `calc`, `ring`, `omega`, `bv_omega`, `bv_decide`, `cs_grind`, `induct_grind`, and reflected tactics ([`examples/readme/sums.hthr`](examples/readme/sums.hthr)):

<!-- checked: examples/readme/sums.hthr -->
```rust
// 0 + 1 + … + n.
fn Nat::triangle(self n: Nat) → Nat {
    match n {
        Zero => 0,
        Succ(k) => k.triangle() + n,
    }
}

theorem Nat::triangle_closed(self n: Nat): 2 * n.triangle() = n * (n + 1) {
    match n {
        Zero => refl,
        Succ(k) => calc {
            2 * Succ(k).triangle() = 2 * (k.triangle() + Succ(k)) := refl,
            = Succ(k) * (Succ(k) + 1) := ring(k.triangle_closed()),
        },
    }
}
```

The standard library ([`lib/std/`](lib/std/)) includes constructive reals, rationals, IEEE 754 and P3109 floating point, ordered algebra, verified collections, regular languages, parsers, and coinductive interaction trees (`CoTree` / `Eutt`).

---

## How Heather earns your trust

A formal compiler is only as credible as its Trusted Computing Base (TCB). Heather structures trust around three commitments:

1. **Untrusted search, small checked boundary:** The elaborator, tactics, SAT/bit-vector solvers, optimizer searchers, register planner, and `.o` lifter are all untrusted. Every theorem and compiled artifact must pass the proof checker; `--deny-axioms` rejects any transitive dependency on a user axiom.
2. **Independent verification roots (`K0`, Lean 4, and `K0.5`):** Alongside Heather's full Rust kernel `Ψ` (`crates/kernel`), Heather maintains a tiny independent core kernel **`K0`** (`crates/core-kernel`, `#![forbid(unsafe_code)]`, zero deps) paired with a **Lean 4 twin `k0_lean`** (with machine-checked metatheory proving the checker sound, and consistent for universe levels within 3, with zero `sorry` and zero custom axioms), a `K0`+Lean-verified bootstrap compiler (`C0`/`c0_high`), and a standalone zero-libc Linux ELF64 checker **`K0.5`** whose `_start` path has a soundness theorem replayed in both checkers, under premises the trust document lists. The optimizing `bytes_level` and `owned fn` compiler theorems are replayed in `K0` and `k0_lean` as well. Most of the library is still checked by `Ψ` alone, and importing from Lean is planned.
3. **Grounded machine semantics and frank boundaries:** Over 120 x86-64 instruction forms are differentially tested against GNU `as` and live x86-64 execution, drop-in `.o`s are cross-tested in C harnesses, and `heather audit-obj` never reports an unproved function as verified.

For the full trust model—including an explicit list of what is verified in `K0` + Lean 4 today vs. `Ψ` today, and every open TCB gap—read **[How Heather Earns Your Trust](docs/how-heather-earns-trust.md)** and **[Trust & Bootstrap Status](docs/kernel/trust-and-bootstrap-status.md)**.

---

## Trying it

```sh
cargo build --release -p heather-cli

# Typecheck a verified drop-in module (first run checks its stdlib imports; --cache reuses them)
target/release/heather check --cache examples/owned-native/dropin.hthr

# Emit certified System V assembly to link from C
target/release/heather compile-owned examples/owned-native/dropin.hthr memchr8 --asm memchr8.s

# Compile & run verified CRC-32 natively on Linux x86-64
target/release/heather compile-owned examples/owned-native/crc.hthr crc32 --run \
    --arg 0 --arg 'str:123456789'

# Export a module to the independent minimal kernel K0 and check it strictly
target/release/heather export-k0 --check --strict lib/std/nat.hthr
```

The first check of a file checks the library modules it imports, which takes a few minutes; `--cache` stores module images so subsequent checks take seconds. [`examples/owned-native/README.md`](examples/owned-native/README.md) walks through more native examples (`fresh`, `filters`, `swar_table`, `bitcount`, `dropin`).

---

## What to read next

| Document | What it covers |
| :--- | :--- |
| **[Principles](PRINCIPLES.md)** | Heather's architectural commitments: one language to bytes, proof-carrying optimization, minimal kernel, and independent trust roots. |
| **[How Heather Earns Your Trust](docs/how-heather-earns-trust.md)** | Assurance model, untrusted search vs. checked proofs, `K0` + Lean 4 + `K0.5`, ISA grounding, and open TCB gaps. |
| **[Research-Tree & Capability Map](docs/research-tree-map.md)** | Living map of what works today across Heather-in-Heather, Verified Linux / drop-in `.o`, Tactics, and downstream horizons. |
| **[Trust & Bootstrap Status](docs/kernel/trust-and-bootstrap-status.md)** | Candid engineering ledger of `K0`, `k0_lean`, `C0`/`c0_high`, `K0.5` ELF64, `Ψ`, and the roadmap to full verified bootstrap. |
| **[Native Compiler Architecture](docs/native/architecture.md)** | One-page map of `owned fn` → `bytes_level` → x86-64/ELF/SysV `.s` and foreign `.o` lifting. |
| **[Proof Guide](docs/proof-guide.md)** | Concise reference to Heather's surface syntax, tactics (`bv_decide`, `cs_grind`, `induct_grind`, `omega`, `ring`), and proof idioms. |
| **[Language Book](book/)** & **[Docs Map](docs/README.md)** | Tutorial book and full index of design documents across kernel, elaborator, native compilation, tactics, and stdlib. |

## Repository layout

- `lib/std/`: standard library (math, floats, collections including `SparseSet` and `SwissTable`, x86-64/Linux models, tactics in Heather).
- `lib/native/`: verified native compiler (`bytes_level`, `FunctionIR`, `SHA-256`/`SHA-512`).
- `lib/c0/`: `K0`+Lean-verified bootstrap compiler (`C0`/`c0_high`) and standalone `K0.5` ELF64 checker.
- `lib/lang/`: ownership (`owned fn`) and Heather's self-hosted lexer.
- `crates/`: `kernel` (`Ψ`), `core-kernel` (`K0` Rust + `lean/` Lean 4 twin & metatheory), `elab`, `syntax`, `cli` (`heather`), `linked` (compiled Heather linked into Rust), `lsp`, `cache`.
- `examples/`: checked examples (`owned-native/`, `readme/`, `sort/`, `x86-native/`, `binary-search/`, `utf8/`).
- [Core queue](work/README.md) and `issues/` track current outcomes and individual tasks.
  Run `scripts/issue serve --port 8766` for the [local viewer](http://127.0.0.1:8766/).
- `vendor/`: third-party material under its own licences (`THIRD-PARTY-NOTICES.md`).

## Licence

Heather is licensed under either of the [Apache License, Version 2.0](LICENSE-APACHE) or the [MIT license](LICENSE-MIT), at your option. The directories under `vendor/` are other people's work, or translations of it, and keep their own licences; [`THIRD-PARTY-NOTICES.md`](THIRD-PARTY-NOTICES.md) lists them.
