# Owned Native Ergonomics & "Magick" Roadmap

> **Status (2026-12-05 — mostly landed in Waves 1–4):** Almost all of Tiers
> 1–2 (`&mut` nested loops, `place_diag`, auto-`decreases`, `xs[i]` auto-bounds,
> `else if`/`+=`/`!=`/`b'a'`, `induct_grind` on `xs[i]` loops, `bv_omega` word
> guards, closed-form `crates/linked` `OWNED.tsv`) and much of Tier 3 (unsigned
> `/`/`%`, `.as_u8()` casts, flat enums, multi-arm `match`, uniform-width packed
> `List<Tok>`, `Fresh` Stages 1–4) have now shipped. Remaining items live in
> `issues/owned-io-fresh-buffers.md` (Stage 5),
> `issues/owned-packed-records-followups.md`, and
> `issues/owned-div-rem-and-stack-arrays.md` (Part 2 stack arrays). For the
> live overview, see [`docs/native/architecture.md`](architecture.md) and
> [`docs/research-tree-map.md`](../research-tree-map.md).

Where `owned fn` → native x86-64 (`heather compile-owned`,
`docs/native/owned-native-cli.md`) stands today, what a 3-program real-world
stress test exposed, and the prioritized roadmap to make writing *and proving*
real systems/compiler programs in `owned fn` feel effortless — without giving
up zero-axiom verification.

## 1. Where Things Stand (2026-12-04 Stress Test)

Three realistic imperative kernels were written in today's `owned fn` surface
and tested through `heather check` + `heather compile-owned`:

| Program | Shape | Result today | What it revealed |
|---|---|---|---|
| `uf_find` + `uf_union` | Path-halving union-find (`&mut List<u64>`, helper call, `while` + `break`) | **Compiled, zero-axiom certified, ran natively (437 B x86-64)** | Flat-array imperative data structures with helper calls already work end-to-end. |
| `sort_u64` | In-place insertion sort (nested `while` mutating `&mut List<u64>`, then outer write `xs[j] := key`) | **Compiles, certifies, runs** (was: refused by `owned` checker) | The reflector took only single-`#` names as lifted loops, so `f#run#run` was a call answering `State.xs`, a **read-only view** in the outer loop; fixed (`[[owned-nested-loop-mut-buffer]]`, `examples/owned-native/nested.hthr`). |
| `lex_tokens` (natural) | Multi-kind lexer (`while i < n` with inner `while i < n` loops for idents/digits) | **Refused by termination checker** | Inner `while i < n { i := i + 1; }` returns an opaque `i__1` — doesn't publish `i_start <= i_end <= n`, forcing fake fuel counters (`[[loop-auto-decreases-and-monotonicity]]`). |
| `lex_tokens` (with fuel counter) | Same lexer, 3 `&mut List<u64>` outputs, 2 inner `while`s in nested `if/else` | **Compiles, certifies, runs** (was: silent `place_program` refusal) | Same nested-loop root cause; `place_diag` now reports where and why `place` refuses, and the certificate stages routine scopes (`[[place-structured-diagnostics]]`). |

Landed: the reflector's `if`-write after a word join, nested-loop outer words, and `&mut u64` parameters (`[[owned-if-write-after-word-join]]`, `[[owned-nested-loop-pass-words]]`, `[[owned-mut-word-loop-state]]`; lib/_tests/lang/ownership/owned_word_state_tests.hthr).

Already in flight in parallel tracks:
- Unconditional source-to-x86 `EndToEnd` certificate (`[[compile-owned-end-to-end-certificate]]`)
- Planner closing moves on joins in loop passes + lifting the 8-slot frame cap via `disp32`/`imm32` (`[[bytes-level-plan-nested-join-in-pass]]`, `[[bytes-level-planner-limits]]`)
- Dynamic buffer allocation via `Fresh` (`[[owned-io-fresh-buffers]]`)

## 2. The Idealized Target

What `lex_tokens` *should* look like to write in Heather:

```heather
enum TokKind { Ident, Num, Sym }
record Tok { kind: TokKind, start: u64, end: u64 }

owned fn lex_tokens(text: &[u8], out: &mut Vec<Tok>) {
    let mut i: u64 = 0;
    while i < text.len() {                          // auto `decreases` + native u64 len
        let b = text[i];                            // u64 index; unchecked load auto-proved
        if b == b' ' || b == b'\t' || b == b'\n' {  // `==`, byte char literals
            i += 1;                                 // compound assign
        } else if is_alpha(b) {                     // `else if`
            let start = i;
            i += 1;
            while i < text.len() && is_ident_cont(text[i]) { i += 1; }  // auto-publishes `start < i <= text.len()`
            out.push(Tok(Ident, start, i));         // flat struct/enum in growable Vec
        } else if is_digit(b) {
            let start = i;
            i += 1;
            while i < text.len() && is_digit(text[i]) { i += 1; }
            out.push(Tok(Num, start, i));
        } else {
            out.push(Tok(Sym, i, i + 1));
            i += 1;
        }
    }
}
```

And its behavioral spec — or `sort_u64`'s sortedness/permutation spec — should
be a short theorem (or `ensures` clause) closed largely by `cs_grind()` /
`induct_grind()`, composing automatically with `compile-owned`'s unconditional
`EndToEnd` x86 certificate.

## 3. Workstreams & Sub-Issues

Hub issue: `[[owned-ergonomics-and-magick]]`.

### Tier 1 — Immediate Bugs & Diagnostic Clarity
1. ~~**Nested-loop `&mut` rebinding**~~ (done: `[[owned-nested-loop-mut-buffer]]`) —
   fix lifted inner loops turning mutated `&mut List<T>` parameters into
   read-only views in the enclosing loop (`sort_u64`).
2. ~~**Structured, never-silent `place` diagnostics**~~ (done: `place_diag`, `[[place-structured-diagnostics]]`) —
   stop maintaining a separate untrusted `place_why` guesser that drifts from
   `place`; report the exact failing function, statement/node, environment, and
   reason directly from placement (elaborate structured "where + rough why"
   rather than brittle heuristics, ideal for both humans and AI agents), and
   fix whatever refused `lex_tokens`.

### Tier 2 — High-Leverage Compiler "Magick"
3. **Auto `decreases` inference + inner-loop monotonicity auto-publishing**
   (`[[loop-auto-decreases-and-monotonicity]]`) — infer `decreases` for standard
   counter loops (`while i < n`, `while 0 < left`, `for`) and auto-prove simple
   loop postconditions (`i_start <= i_end`, `i_start <= n -> i_end <= n`) so
   nested scanners/parsers need neither fuel counters nor manual `on ?dec1`.
4. **Native `u64` indexing `xs[i]` with automatic bounds discharge**
   (`[[owned-u64-indexing-auto-bounds]]`) — allow `u64` indices directly on
   buffers/slices (`xs[i]`, `xs[i] := v`), expose `u64` length, and discharge
   `i.toNat() < xs.len()` from in-scope `i < xs.len()` guards automatically so
   loads/stores lower as unchecked x86 instructions without guarded-join
   explosion (`wide16`, `lex_tokens`).
5. **Surface ergonomics & retiring `.eq_bit` / `.unsigned_lt_bit`**
   (`[[owned-surface-ergonomics]]`) — `else if`, `+=`/`-=`, byte char literals
   (`b'a'`), boolean `==`/`!=`/`<`/`<=` on words (retiring `.eq_bit` and
   `(0: u64).unsigned_lt_bit(n)` noise), plus `continue` / early `return`.
   **Landed 2026-12-04**: `a == b` on the relation rung, relations decided in
   any `Bool` position, `+= -= *= |= &= ⊕=`; `filters.hthr`/`kernels.hthr`
   rewritten without `.eq_bit`. Left: ASCII `!=` (`[[bang-eq-ascii-ne]]`),
   `return` inside an owned loop (`[[owned-return-inside-loops]]`).

### Tier 3 — Richer Programs (Toward Lexer, E-Graph, Compiler Passes, Real Tools)
6. **Dynamic allocation & growable collections** (`[[owned-io-fresh-buffers]]`,
   `[[arena-handles-push-and-new-vec]]`) — `Stmt::Fresh` placed against a
   bump/`mmap` allocator, plus `Vec<T>` / `HashMap` / `Arena` over flat structs
   and enums (eliminating parallel `List<u64>` tables).
7. **Other program features to queue next:**
   - **Slices & disjoint sub-borrows** (`&xs[a..b]`, `split_at_mut`,
     `[[rt-several-written-spans]]`) for divide-and-conquer (quicksort,
     mergesort, parallel/windowed passes).
   - **Flat `struct` / `enum` elements in buffers + `match` lowering** (packed
     records/tagged unions in `List<T>`/`Vec<T>` without SoA boilerplate).
   - **Word division, remainder, signed arithmetic, variable shifts**
     (`[[ownership-variable-shift-amount]]`, `[[x86-idiv-signed-division]]` —
     removes `wc_c`'s manual repeated-subtraction decimal formatting).
   - **Small stack-allocated fixed arrays** (`[u64; N]` for SHA state, scratch
     tables, small lookup tables).
   - **Direct `crates/linked` export ergonomics** so any certified `owned fn`
     (e.g., `uf_union` / native e-graph / lexer) can be linked straight into
     `heather` with one declaration.

### Tier 4 — Making Behavioral Property Proofs Trivial
8. **Behavioral property proofs over `owned fn`s**
   (`[[owned-behavioral-proof-ergonomics]]`) — test and smooth out proving
   functional correctness properties (`sort_u64` produces a sorted permutation,
   `uf_union` preserves equivalence classes, `lex_tokens` covers `[0, n)`) using
   structured loop invariants + `cs_grind()`, and composing them cleanly with
   `compile-owned`'s unconditional `EndToEnd` certificate.
   **Union-find done (2026-12-04):** `uf_find`/`uf_union` proved with no
   axioms (length, validity, root preservation under path halving, class
   merge) in `lib/_tests/lang/ownership/owned_union_find_tests.hthr`, with
   `List::put` laws registered for `cs_grind` in
   `lib/lang/ownership/owned_laws.hthr`. The remaining friction (no
   `invariant` on owned loops, `induct_grind` not following a lifted loop,
   word guards vs word facts) is itemized in the issue and filed as
   `[[owned-loop-invariant-facts]]`, `[[induct-grind-functional-induction]]`
   and `[[word-guard-proof-gaps]]`.
